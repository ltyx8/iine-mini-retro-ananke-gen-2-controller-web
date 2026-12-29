#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""bridge.py —— 本地桥：网页 ↔ 手柄（PyWinRT 直连 BLE）

**为什么需要它**

Windows 上已经被系统连着的手柄不再广播，Web Bluetooth 的 `requestDevice()`
经常扫不到（扫到了也未必抢得到 GATT 连接）。这个桥用 WinRT 直接打开已配对设备
的 AE40 私有服务，网页改成走 HTTP 调它 —— 协议本身完全不变，仍是
`B4|LEN|SEQ|CC|msgpack`。

**一个进程干两件事**

  · 静态站点：`/`、`/keymap.html`、`/assets/*`、`/data/*`（同源，省掉 CORS）
  · BLE 桥：  `/api/status` / `/api/send` / `/api/connect` / `/api/close`

**用法**

    python bridge.py                      # 127.0.0.1:8848，自动连 IINE_mouse
    python bridge.py --port 8850
    python bridge.py --addr F8:B4:9A:CC:71:CE
    python bridge.py --no-auto            # 只起服务，等网页点「连接」

浏览器打开 http://127.0.0.1:8848/keymap-new.html（旧版 keymap.html 仍可直接访问）
"""
import argparse
import asyncio
import collections
import concurrent.futures
import json
import os
import socket
import sys
import threading
import time
import traceback
import hashlib
from dataclasses import dataclass, asdict
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer

import winrt_link as W

BUILD_ID = 'ble-diagnostics-20261216'
# Frozen builds use the executable timestamp; source runs include a content hash.
if not getattr(sys, 'frozen', False):
    with open(__file__, 'rb') as _source:
        BUILD_ID += '-' + hashlib.sha256(_source.read()).hexdigest()[:10]
else:
    BUILD_ID += '-' + str(int(os.path.getmtime(sys.executable)))


@dataclass
class Candidate:
    addr: str
    source: str
    name: str = ''
    address_type: str | None = None
    connectable: bool | None = None
    manufacturer_data: dict | None = None
    seen_at: float | None = None
    rssi: int = -999


def require_success(result, stage):
    status = getattr(result, 'status', result)
    if int(status) != 0:
        raise RuntimeError(f'{stage}: status={getattr(status, "name", status)}({int(status)}), protocol_error={getattr(result, "protocol_error", None)}')
    return result

FROZEN = getattr(sys, "frozen", False)
# 只读资源（网页）：单文件 exe 会被解到 _MEIPASS，源码运行时就在脚本旁边
BASE_DIR = getattr(sys, "_MEIPASS", os.path.dirname(os.path.abspath(__file__)))
# 可写状态（地址缓存）：放 exe 所在目录，不放临时解包目录
APP_DIR = os.path.dirname(sys.executable) if FROZEN else os.path.dirname(os.path.abspath(__file__))
WEB_DIR = os.path.join(BASE_DIR, "web")
# 初始 MTU 为 23；App 建链后请求 517，Windows 使用系统协商值。
# 每片净载荷 = MTU - 7 = 16，帧长 4+16 = 20 = MTU-3，正好卡在写入上限。
# 原来用 20 会写出 24 字节的帧，MTU 只有 23 时直接超限。
DEFAULT_CHUNK = 16

# 同一手柄可能广播多个身份。地址类型取自实际广播，不从名称或 MAC 位推断。
GAMEPAD_HINTS = ("iine", "ig05", "gamepad", "controller", "良值")

# App 认设备的真正依据（JoyMiProductRegistry.<clinit>）：
#   复古迷你手柄2 = vid 1000 / pid 2001，scanIdentifier = "ig05"
# JoyMiManager 拿这个标识去**厂商广播数据**（AD 0xFF）里做 contains 匹配，
# 名字只是兜底（JOYMI_DEVICE_NAME_KEYWORDS = IINE_ / Wireless Controller）。
# 所以「没名字也能认出来」是对的：标识在 manufacturerData 里，不在名字里。
JOYMI_SCAN_ID = b"ig05"


def _rssi(d):
    """bleak 0.22 起 rssi 从 BLEDevice 挪到了 advertisement_data，两边都兜一下。"""
    r = getattr(d, "rssi", None)
    if r is None:
        ad = getattr(d, "advertisement_data", None)
        r = getattr(ad, "rssi", None) if ad is not None else None
    return r if r is not None else -999


ADDR_CACHE = os.path.join(APP_DIR, ".bridge_addr")

# 进程内「这个地址刚失败过」的短名单：切档后配对表里会留着好几条 IINE_mouse，
# 没有它的话 resolve 每轮都会把同一个死地址再交上去，白撞到天荒地老。
_BAD: dict[str, float] = {}
BAD_TTL = 180.0


def _mark_bad(addr: str):
    if addr:
        _BAD[addr] = time.time()


def _addr_ok(addr: str) -> bool:
    t = _BAD.get(addr)
    return not (t and (time.time() - t) < BAD_TTL)


def _load_last_addr():
    try:
        with open(ADDR_CACHE, "r", encoding="utf-8") as f:
            a = f.read().strip()
        return a or None
    except Exception:
        return None


def _save_last_addr(a: str):
    try:
        with open(ADDR_CACHE, "w", encoding="utf-8") as f:
            f.write(a)
    except Exception:
        pass


def _clear_last_addr():
    """地址一旦证明没服务表就扔掉，否则每次启动都要在死地址上白等两轮。"""
    try:
        os.remove(ADDR_CACHE)
    except Exception:
        pass


def _peek_cmd(buf) -> str | None:
    """从 msgpack map 里抠出 cmd 字段。

    V1 的回包永远是 `{cmd: "ret_xxx", ...}`，cmd 一定是第一个 key，
    所以不用通用解码器，按 fixstr / str8 两种长度形式读一下就够。
    """
    try:
        if not buf or not (0x80 <= buf[0] <= 0x8F):     # 必须是 map
            return None
        i = 1
        k = buf[i]; i += 1                              # key
        if 0xA0 <= k <= 0xBF:
            i += k & 0x1F
        elif k == 0xD9:
            i += 1 + buf[i]
        else:
            return None
        v = buf[i]; i += 1                              # value
        if 0xA0 <= v <= 0xBF:
            return buf[i:i + (v & 0x1F)].decode("utf-8", "replace")
        if v == 0xD9:
            return buf[i + 1:i + 1 + buf[i]].decode("utf-8", "replace")
    except Exception:
        return None
    return None


def _expect_resp(payload) -> str | None:
    """请求 cmd → 期望的回包 cmd：get_kb / set_kb 都回 ret_kb。"""
    c = _peek_cmd(payload)
    if not c or "_" not in c:
        return None
    head, tail = c.split("_", 1)
    return ("ret_" + tail) if head in ("get", "set") else None


# ---------------------------------------------------------------- 按键定位（s_key_test / g_kt）
# 与良值 2.0.8 原生层一致：{cmd:"s_key_test", map:[{sw:u8, gk:u8}]}，PID 2001 只走 gk=0。
# 实体键码与 V1 槽位号一致（O2.<clinit>）：0=A 1=B 3=X 4=Y 6=L 7=R 8=ZL 9=ZR
# 10=− 11=+ 12=Home 15=CAP 16~19=方向 23=M1（13/14=L3/R3、22=Fn、24~28=M2~M6 本机无对应槽位，忽略）。

GKT_VALID_SLOTS = frozenset((0, 1, 3, 4, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 23))
INPUT_COND = threading.Condition()
INPUT_EVENTS = collections.deque(maxlen=256)
INPUT_SEQ = 0
INPUT_SESSION = 0


def build_key_test(enable: bool, gk: int = 0) -> bytes:
    inner = (bytes([0x82])
             + W.mp_str("sw") + bytes([0xCC, 1 if enable else 0])
             + W.mp_str("gk") + bytes([0xCC, gk & 0xFF]))
    return (bytes([0x82])
            + W.mp_str("cmd") + W.mp_str("s_key_test")
            + W.mp_str("map") + bytes([0x91]) + inner)


def parse_gkt(msg: dict):
    """把 g_kt 解码成 {raw_keys, slots}；既支持 map 字典也支持 [map]，key 支持 bin(bytes) 或数组。"""
    if not isinstance(msg, dict) or msg.get("cmd") != "g_kt":
        return None
    m = msg.get("map")
    if isinstance(m, list):
        m = next((x for x in m if isinstance(x, dict)), {})
    if not isinstance(m, dict):
        return None
    raw_key = m.get("key")
    codes = []
    if isinstance(raw_key, (bytes, bytearray, memoryview)):
        codes = [int(b) for b in raw_key]
    elif isinstance(raw_key, list):
        if any(not isinstance(x, int) or isinstance(x, bool) for x in raw_key):
            return None
        codes = list(raw_key)
    elif raw_key is None:
        # 官方 O2.b：没有 key 字段时至少要带一个扳机/轴字段
        if not any(k in m for k in ("tr", "l2", "r2", "lr", "rr", "lx", "ly", "rx", "ry")):
            return None
    else:
        return None

    # 扳机模拟量 > 0 视为按下 ZL / ZR（官方解析器同款兜底）
    tr = m.get("tr") if isinstance(m.get("tr"), list) else []
    l2 = tr[0] if len(tr) > 0 and isinstance(tr[0], (int, float)) else m.get("l2")
    r2 = tr[1] if len(tr) > 1 and isinstance(tr[1], (int, float)) else m.get("r2")
    if isinstance(l2, (int, float)) and not isinstance(l2, bool) and l2 > 0:
        codes.append(8)
    if isinstance(r2, (int, float)) and not isinstance(r2, bool) and r2 > 0:
        codes.append(9)

    raw_keys, slots = [], []
    for c in codes:
        if c not in raw_keys:
            raw_keys.append(c)
        if c in GKT_VALID_SLOTS and c not in slots:
            slots.append(c)
    return {"raw_keys": raw_keys, "slots": slots}


def _bump_input_session():
    """更换一轮输入会话并唤醒所有长轮询（前端据 session 变化丢弃旧游标）。"""
    global INPUT_SESSION
    with INPUT_COND:
        INPUT_SESSION += 1
        INPUT_EVENTS.clear()
        INPUT_COND.notify_all()


def _push_input_event(ev):
    global INPUT_SEQ
    with INPUT_COND:
        INPUT_SEQ += 1
        INPUT_EVENTS.append({"seq": INPUT_SEQ, "ts": round(time.time(), 3), **ev})
        INPUT_COND.notify_all()


def _ble_paired_from_registry() -> list[tuple[str, str]]:
    """注册表版配对表：HKLM\\...\\BTHPORT\\Parameters\\Devices。

    键名就是 MAC 去掉冒号的正序十六进制（`586371aa5176` → 58:63:71:AA:51:76），
    `Name` 是 REG_BINARY（这台机器上是单字节 ASCII），不是普通字符串。

    为什么要它：winrt-runtime 3.x 里 `DeviceInformation.find_all_async` 的
    重载签名变了，传几个参数都报 `TypeError: Invalid parameter count`，
    整条配对表兜底直接失效（鼠标档连 Windows 后不广播，就再也找不到设备）。
    注册表这条路不依赖那套 API，稳定得多。
    """
    out: list[tuple[str, str]] = []
    rows: list[tuple[int, str, str]] = []
    try:
        import winreg
    except ImportError:
        return out
    path = r"SYSTEM\CurrentControlSet\Services\BTHPORT\Parameters\Devices"
    try:
        root = winreg.OpenKey(winreg.HKEY_LOCAL_MACHINE, path)
    except OSError:
        return out
    with root:
        i = 0
        while True:
            try:
                sub = winreg.EnumKey(root, i)
            except OSError:
                break
            i += 1
            if len(sub) != 12:
                continue
            try:
                raw = bytes.fromhex(sub)
            except ValueError:
                continue
            # 键名就是 MAC 去掉冒号的正序十六进制（`586371aa5176` →
            # 58:63:71:AA:51:76），和 PnP 里的 `BTHLE\DEV_586371AA5176` 一致。
            # 别按小端反转 —— 2026-12-06 就是这么把地址搞反、连接一直打不开的。
            mac = ":".join(f"{b:02X}" for b in raw)
            name = ""
            last = 0
            try:
                with winreg.OpenKey(root, sub) as k:
                    val, _typ = winreg.QueryValueEx(k, "Name")
                    if isinstance(val, (bytes, bytearray)):
                        raw_b = bytes(val)
                        # 实测这台机器上存的是**单字节 ASCII**（b'IINE_mouse'），
                        # 按 utf-16 读会得到「䥉䕎浟畯敳」这种 CJK 乱码。
                        # 但别的系统可能真是 UTF-16LE（一半字节是 00），按密度区分。
                        if raw_b and raw_b.count(0) * 2 >= len(raw_b):
                            name = raw_b.decode("utf-16-le", "ignore").rstrip("\x00")
                        else:
                            name = raw_b.decode("utf-8", "ignore").rstrip("\x00")
                    elif isinstance(val, str):
                        name = val
                    # LastConnected 是 FILETIME（int）：同一手柄切档会留下多条
                    # IINE_mouse 记录，只有最新的那条是活的，靠它排序。
                    try:
                        v, _t = winreg.QueryValueEx(k, "LastConnected")
                        last = int(v) if isinstance(v, int) else 0
                    except OSError:
                        last = 0
            except OSError:
                pass
            rows.append((last, name, mac))
    rows.sort(key=lambda r: -r[0])
    return [(name, mac) for _last, name, mac in rows]


async def _paired_addrs() -> list[tuple[str, str]]:
    """Windows 已配对的 **BLE** 设备（name, mac）。2 秒内出不了结果就当没有。

    用途：鼠标档（IINE_mouse）连上 Windows 后**不再广播**，扫描一无所获，
    但系统里的配对记录还在 —— 这是唯一能自动找回它的路。

    两条来源按可靠性排：注册表（不依赖 Runtime 版本）→ DeviceInformation
    （老环境能用，winrt 3.x 会抛 TypeError，留给 except 兜住）。

    另注意手柄切到 Switch 模式后是被当成**经典蓝牙 HID**（BTHENUM\\DEV_xxx，
    名字 Pro Controller）的身份不等于配置用 BLE 身份，不能据此判断有无 AE40。
    """
    out = _ble_paired_from_registry()
    if out:
        return out
    try:
        from winrt.windows.devices.bluetooth import BluetoothLEDevice
        from winrt.windows.devices.enumeration import DeviceInformation, DeviceInformationKind
        infos = await asyncio.wait_for(DeviceInformation.find_all_async(
            BluetoothLEDevice.get_device_selector(), [],
            DeviceInformationKind.ASSOCIATION_ENDPOINT), 2.0)
        for it in infos:
            try:
                # id 形如 BluetoothLE#BluetoothLE<本机mac>-<远端mac>
                raw = (it.id or "").split("-")[-1]
                if raw.count(":") == 5:
                    out.append((it.name or "", raw.upper()))
            except Exception:
                continue
    except Exception:
        pass
    return out


async def _gatt_services(dev, cache=None):
    """按缓存模式取 GATT 服务表，兼容两代 pywinrt。

    winrt-runtime 2.x 只有一个重载 `get_gatt_services_async(cache)`；
    3.x 把它拆成了两个方法，带 cache 的那个叫
    `get_gatt_services_with_cache_mode_async(cache)` —— 再往老名字里塞参数会抛
    `TypeError: Invalid parameter count`，表现成「一连接就失败」。
    """
    if cache is None:
        return await dev.get_gatt_services_async()
    fn = getattr(dev, "get_gatt_services_with_cache_mode_async", None)
    if fn is not None:
        return await fn(cache)
    return await dev.get_gatt_services_async(cache)


async def resolve_candidates(hint=None, fresh=False):
    """历史身份只做候选；fresh 必须重新扫描。"""
    if not fresh:
        candidates = []
        if hint and hint.lower() not in ('auto', '', 'none'):
            candidates.append(Candidate(hint.upper(), 'explicit'))
        for name, mac in await _paired_addrs():
            if any(h in name.lower() for h in ('iine', 'ig05', '良值')):
                candidates.append(Candidate(mac.upper(), 'paired', name))
        last = _load_last_addr()
        if last:
            candidates.append(Candidate(last.upper(), 'cache'))
        return list({c.addr: c for c in reversed(candidates)}.values())[::-1]

    from winrt.windows.devices.bluetooth.advertisement import (
        BluetoothLEAdvertisementWatcher, BluetoothLEScanningMode)
    found = {}
    loop = asyncio.get_running_loop()

    def received(_sender, args):
        # Copy WinRT data on the callback thread; merge only on the event loop.
        at = {0: 'public', 1: 'random'}.get(int(args.bluetooth_address_type))
        candidate = Candidate(
            ':'.join(f'{v:02X}' for v in args.bluetooth_address.to_bytes(6, 'big')),
            'scan', args.advertisement.local_name or '', at,
            None if int(args.advertisement_type) == 4 else bool(args.is_connectable),
            {str(d.company_id): bytes(d.data).hex() for d in args.advertisement.manufacturer_data},
            time.time(), args.raw_signal_strength_in_dbm)
        loop.call_soon_threadsafe(merge_advertisement, found, candidate)

    watcher = BluetoothLEAdvertisementWatcher()
    watcher.scanning_mode = BluetoothLEScanningMode.ACTIVE
    token = watcher.add_received(received)
    try:
        watcher.start()
        await asyncio.sleep(3.5)
    finally:
        watcher.stop()
        watcher.remove_received(token)
    candidates = [c for c in found.values() if is_target(c)]
    candidates.sort(key=lambda c: (not is_tagged(c), -c.rssi))
    for c in candidates:
        print('[桥] 当前广播 ' + json.dumps(asdict(c), ensure_ascii=False))
    return [c for c in candidates if c.connectable is not False]


def is_tagged(candidate):
    return any(JOYMI_SCAN_ID in bytes.fromhex(v).lower()
               for v in (candidate.manufacturer_data or {}).values())


def is_target(candidate):
    return is_tagged(candidate) or any(h in candidate.name.lower() for h in GAMEPAD_HINTS)


def merge_advertisement(found, candidate):
    key = (candidate.addr, candidate.address_type)
    old = found.get(key)
    if old:
        candidate.name = candidate.name or old.name
        candidate.manufacturer_data = {**(old.manufacturer_data or {}), **(candidate.manufacturer_data or {})}
        if candidate.connectable is None:
            candidate.connectable = old.connectable
    found[key] = candidate


# ---------------------------------------------------------------- BLE 设备

class LinkLost(RuntimeError):
    """GATT 链路已经断了（手柄关机 / 换档位 / 被经典蓝牙抢走）。

    区别于「命令超时」：超时是链路活着但没回包，这条是链路本身没了。
    网页要据此提示「已断开」并触发重连，而不是让用户看到 HTTP 500。
    """


# 「对象已关闭」「设备不可达」这类 WinError，一律当成链路丢失
_LINK_LOST_CODES = (-2147483629,   # 0x80000013 该对象已关闭
                    -2147483638,   # 0x8000000A 数据无效 / 已断开
                    -2147023728)   # 0x80070490 找不到元素


def _is_link_lost(e: BaseException) -> bool:
    if isinstance(e, LinkLost):
        return True
    winerr = getattr(e, "winerror", None)
    if isinstance(winerr, int) and winerr in _LINK_LOST_CODES:
        return True
    msg = str(e).lower()
    for kw in ("该对象已关闭", "object has been closed", "已关闭",
               "未连接", "unreachable", "not connected", "not found"):
        if kw in msg:
            return True
    return False


class Device:
    """一个持久 GATT 连接。所有协程都在主线程的 loop 上跑。"""

    def __init__(self, addr: str, chunk: int = DEFAULT_CHUNK):
        self.addr = addr
        self.candidate = None
        self.diagnostics = collections.deque(maxlen=40)
        self.services = []
        self.chunk = chunk
        self.dev = None
        self.rx = None
        self.tx = None
        self.got = None
        self.lock = None
        self.name = None
        self.bat = None
        self.battery = None
        self.mtu = None
        self.sess = None
        self._loop = None
        self.trace = collections.deque(maxlen=48)
        self.connected = False
        self.last_error = None      # 最近一次失败原因，网页上直接显示
        self._on_changed = None
        self._token = None
        self.resp_q = None
        self._reader_task = None
        self.input_active = False
        self.input_last_poll = 0.0

    def _release(self, close_dev: bool = True):
        """彻底放开当前连接。

        关键：Windows 对同一个 MAC 会返回**同一个** BluetoothLEDevice 实例。
        只 close 不把引用清掉，下次 from_bluetooth_address_async 拿回的就是这个
        已经失效的对象 —— 表现是 get_gatt_services_async 返回 0 个服务，
        于是「断开后再连接」永远连不上，只有重启进程（OS 强制回收）才恢复。

        所以这里要按顺序拆干净：先摘事件回调（它持有 tx 的引用），
        再断引用，最后 close，并强制一次 GC 让 COM 包装真的释放。
        """
        import gc

        self.connected = False
        tx, dev, handler, token = self.tx, self.dev, self._on_changed, self._token

        if tx is not None and (token is not None or handler is not None):
            removed = False
            if token is not None:
                try:
                    tx.remove_value_changed(token)
                    removed = True
                except Exception:
                    pass
            if not removed and handler is not None:
                try:
                    tx.remove_value_changed(handler)
                except Exception:
                    pass
        self._on_changed = None
        self._token = None

        rt, self._reader_task = self._reader_task, None
        if rt is not None and not rt.done():
            lp = self._loop
            if lp is not None and lp.is_running():
                try:
                    lp.call_soon_threadsafe(rt.cancel)
                except Exception:
                    pass
        self.resp_q = None
        if self.input_active:
            self.input_active = False
            _bump_input_session()

        self.rx = self.tx = self.bat = None
        for service in self.services:
            try:
                service.close()
            except Exception:
                pass
        self.services = []
        sess, self.sess = self.sess, None
        if sess is not None:
            try:
                sess.maintain_connection = False
            except Exception:
                pass
            try:
                sess.close()
            except Exception:
                pass
        if self.got is not None:
            while not self.got.empty():
                try:
                    self.got.get_nowait()
                except Exception:
                    break
        self.got = None
        self.battery = None
        self.mtu = None

        if close_dev and dev is not None:
            try:
                dev.close()
            except Exception:
                pass
        self.dev = None

        del tx, dev, handler, token
        gc.collect()

    def log_stage(self, stage, **details):
        row = dict(time=time.time(), stage=stage, addr=self.addr, **details)
        self.diagnostics.append(row)
        print('[桥] ' + json.dumps(row, ensure_ascii=False))

    async def connect(self, attempts: int = 3, force_uncached: bool = False):
        from winrt.windows.devices.bluetooth import BluetoothLEDevice, BluetoothCacheMode, BluetoothAddressType
        from winrt.windows.devices.bluetooth.genericattributeprofile import (
            GattClientCharacteristicConfigurationDescriptorValue as CCCD)

        mac = int(self.addr.replace(":", ""), 16)

        # 先把上一轮连接放干净；只有真断过一个活连接才需要等系统放手，
        # 冷启动（本来就没连）等这 1 秒纯属浪费。
        # 另外 App 的做法是 stopScan() 之后再 connectGatt —— 扫描器还活着时直连
        # 容易拿到 Unreachable，所以冷启动也给 0.25 秒让蓝牙栈收尾。
        had = self.dev is not None
        self._release(close_dev=True)
        await asyncio.sleep(1.0 if had else 0.25)

        last = None
        for attempt in range(1, attempts + 1):
            if attempt > 1:
                await asyncio.sleep(0.8 * attempt)
            dev = None
            try:
                started = time.monotonic()
                c = self.candidate or Candidate(self.addr, 'unknown')
                self.log_stage('open', candidate=asdict(c))
                if c.address_type is not None:
                    at = BluetoothAddressType.RANDOM if c.address_type == 'random' else BluetoothAddressType.PUBLIC
                    dev = await BluetoothLEDevice.from_bluetooth_address_async(mac, at)
                else:
                    dev = await BluetoothLEDevice.from_bluetooth_address_async(mac)
                if dev is None:
                    raise RuntimeError(
                        f"打不开设备 {self.addr}（不在范围内 / 已关机休眠 / 被别的设备连着）")
                self.dev = dev
                self.name = dev.name if dev.name else c.name
                self.log_stage('session', connection_status=int(dev.connection_status))
                from winrt.windows.devices.bluetooth.genericattributeprofile import GattSession
                self.sess = await asyncio.wait_for(GattSession.from_device_id_async(dev.bluetooth_device_id), 5)
                if self.sess is None:
                    raise RuntimeError('session: 无法创建 GATT 会话')
                self.sess.maintain_connection = True

                # 第 1 次走缓存（快）；失败后强制 UNCACHED 重新发现服务，
                # 否则 Windows 会把上一次的（空）服务表直接还回来。
                # force_uncached：扫描刚抓到的新地址必须直接重发现 —— 系统缓存里
                # 存的是上一次（连不上时）的空表，走 CACHED 永远读到 0 个服务。
                use_uncached = force_uncached or attempt > 1
                cache = BluetoothCacheMode.UNCACHED if use_uncached else BluetoothCacheMode.CACHED
                self.log_stage('services_start', cache=str(cache))
                res = await asyncio.wait_for(_gatt_services(dev, cache), 12)
                svcs = list(res.services)
                self.services = svcs
                self.log_stage('services', status=str(res.status),
                               protocol_error=getattr(res, 'protocol_error', None),
                               connection_status=int(dev.connection_status),
                               uuids=[str(s.uuid) for s in svcs],
                               elapsed=round(time.monotonic() - started, 3))
                require_success(res, 'services')

                rx = tx = bat = None
                for s in svcs:
                    u = str(s.uuid).lower()
                    if u.startswith("0000180f"):           # Battery Service
                        try:
                            cs = require_success(await asyncio.wait_for(s.get_characteristics_async(), 8), 'battery_characteristics').characteristics
                            if cs:
                                bat = cs[0]
                        except Exception:
                            pass
                        continue
                    if u != W.JOYMI_SVC:
                        continue
                    cs = await asyncio.wait_for(s.get_characteristics_async(), 8)
                    self.log_stage('characteristics', status=str(cs.status), protocol_error=getattr(cs, 'protocol_error', None))
                    require_success(cs, 'characteristics')
                    for c in cs.characteristics:
                        cu = str(c.uuid).lower()
                        if cu == W.AE41:
                            rx = c
                        elif cu == W.AE42:
                            tx = c

                if not rx or not tx:
                    mode = "UNCACHED" if use_uncached else "CACHED"
                    raise RuntimeError(
                        f'services: 发现成功但未找到 AE41/AE42；服务数={len(svcs)}，cache={mode}，'
                        f'connection_status={int(dev.connection_status)}')

                # 关键校验：服务表可能是系统缓存里翻出来的，链路根本没建立。
                # 死地址（切档前的旧 MAC）就会这样「看起来连上了」——实测能拿回
                # AE41/AE42 并读到电量，但 MTU 只有 23、随后立刻掉线，
                # 白占十几秒还让人以为连上了。这里必须确认真链路。
                if int(getattr(dev, "connection_status", 0) or 0) != 1:
                    for _ in range(25):                     # 最多给 2.5 秒
                        await asyncio.sleep(0.1)
                        if int(getattr(dev, "connection_status", 0) or 0) == 1:
                            break
                    else:
                        raise RuntimeError(
                            f"拿到服务表但链路没建立（connection_status="
                            f"{int(getattr(dev, 'connection_status', 0) or 0)}）："
                            f"{self.addr} 多半是切档前的旧地址，服务来自系统缓存")

                self.dev, self.rx, self.tx, self.bat = dev, rx, tx, bat
                _props = int(getattr(rx, "characteristic_properties", 0) or 0)
                print(f"[桥] AE41 属性=0x{_props:02X}"
                      f"{'  WriteWithoutResponse' if _props & 4 else '  Write(with response)'}")
                self.got = asyncio.Queue()
                self.resp_q = asyncio.Queue()
                self.lock = asyncio.Lock()
                self._loop = asyncio.get_event_loop()
                self._reader_task = self._loop.create_task(self._reader_loop(self.got, self.resp_q))

                def on_changed(_s, args):
                    """WinRT 在 **COM 线程**回调，不是事件循环线程。

                    asyncio.Queue 不是线程安全的：直接 put_nowait 只是把数据塞进
                    deque，**不会唤醒**正在 await 的协程。表现就是数据明明 0.2 秒
                    就到了，query 却等到超时才返回（单帧包偶尔蹭到循环轮询，所以
                    get_info 那种小包时好时坏）。必须用 call_soon_threadsafe。
                    """
                    try:
                        raw = W.to_bytes(args.characteristic_value)
                        self.trace.append((time.time(), raw))
                        q = self.got
                        if q is None:
                            return
                        lp = self._loop
                        if lp is not None:
                            lp.call_soon_threadsafe(q.put_nowait, raw)
                        else:
                            q.put_nowait(raw)
                    except Exception:
                        pass

                self._on_changed = on_changed
                self._token = tx.add_value_changed(on_changed)
                self.log_stage('subscribe_start')
                subscription = await asyncio.wait_for(
                    tx.write_client_characteristic_configuration_descriptor_async(CCCD.NOTIFY), 8)
                self.log_stage('subscribe', status=str(subscription))
                require_success(subscription, 'subscribe')
                await asyncio.sleep(0.4)
                await self.tune_connection()
                await self.negotiate_mtu()
                await self.read_battery()
                self.connected = True
                self.last_error = None
                self.log_stage('ready', elapsed=round(time.monotonic() - started, 3))
                return self.name
            except BaseException as e:
                last = e
                self.last_error = f'{self.diagnostics[-1]["stage"]}: {type(e).__name__}: {e}'
                self.log_stage('failed', error=self.last_error)
                self._release()
                if not isinstance(e, Exception):
                    raise
                if attempt < attempts:
                    print(f"[桥] 连接第 {attempt} 次失败：{e} —— 重试")
        raise last if last else RuntimeError("连接失败")

    async def tune_connection(self):
        """把连接参数拉向吞吐优先。

        Windows 默认按省电给 BLE 参数，连接间隔可能到 1.2~2 秒。发一帧等一个
        连接事件、设备回一帧再等一个 —— 一趟就是一个往返，正好卡出「3 秒一条」
        的观感。Android 侧（App）走 requestMtu + 系统高吞吐参数，所以它快。

        两条路都试：
          1. request_preferred_connection_parameters(THROUGHPUT_OPTIMIZED)
          2. GattSession.maintain_connection = True（让系统把这条链路当"正在用"）
        """
        try:
            from winrt.windows.devices.bluetooth import (
                BluetoothLEPreferredConnectionParameters as P)
            params = None
            for name in ("throughput_optimized", "ThroughputOptimized", "THROUGHPUT_OPTIMIZED"):
                try:
                    params = getattr(P, name)
                    break
                except Exception:
                    continue
            if params is None:
                print("[桥] 取不到吞吐优先的预置参数，改用 GATT 会话保活")
            else:
                ok = self.dev.request_preferred_connection_parameters(params)
                print(f"[桥] 连接参数 → 吞吐优先：{ok}")
        except Exception as e:
            print(f"[桥] 设置首选连接参数失败：{type(e).__name__}: {e}")

        if self.sess is not None:
            return
        try:
            from winrt.windows.devices.bluetooth.genericattributeprofile import GattSession
            self.sess = await asyncio.wait_for(
                GattSession.from_device_id_async(self.dev.bluetooth_device_id), 4)
            self.sess.maintain_connection = True
            print(f"[桥] GATT 会话保活已开，pdu={self.sess.max_pdu_size}")
        except Exception as e:
            print(f"[桥] GATT 会话保活失败：{type(e).__name__}: {e}")

    async def negotiate_mtu(self):
        """读系统协商出来的 MTU，把分片调到 MTU-7。

        App 连上第一件事就是 `requestMtu(517)`（日志："Requesting MTU of 517
        after connection."），所以它一帧能装 510 字节，一张 17 条的表一帧发完。
        WinRT **没有** requestMtu，只能读 GattSession 的协商结果。分片按
        MTU-7 走，别再写死 16；只有 MTU 真是 23 时才退回 16。
        """
        self.mtu = None
        try:
            pdu = int(self.sess.max_pdu_size or 0)
            self.mtu = pdu
            self.chunk = max(16, min(pdu - 7, 240)) if pdu > 27 else DEFAULT_CHUNK
            print(f"[桥] MTU={pdu} → 分片 {self.chunk} 字节")
        except Exception as e:
            print(f"[桥] 读 MTU 失败，按 {self.chunk} 字节分片继续：{type(e).__name__}")
        return self.mtu

    async def read_battery(self):
        """标准 GATT 0x180F/0x2A19，和 App 连上后做的一样。读不到就留 None。"""
        self.battery = None
        if not self.bat:
            return None
        try:
            from winrt.windows.storage.streams import DataReader
            r = await self.bat.read_value_async()
            buf = r.value
            if buf is not None and buf.length:
                self.battery = DataReader.from_buffer(buf).read_byte()
        except Exception:
            self.battery = None
        return self.battery

    async def _reader_loop(self, q, resp_q):
        """唯一的 BLE 帧消费者：重组 B4 帧后按 cmd 分流。

        g_kt 是持续推送的通知，绝不能丢给普通 query()（会被当成迟到包丢弃，
        还会打乱重组游标），单独进 INPUT_EVENTS 给按键定位轮询取走。
        """
        buf = bytearray()
        try:
            while True:
                ch = await q.get()
                if len(ch) < 4:
                    continue
                if ch[2] & 0x80:
                    buf = bytearray(ch[4:])
                elif buf:
                    buf += ch[4:]
                else:
                    continue
                if (ch[2] & 0x7F) != 1:
                    continue
                payload = bytes(buf)
                buf.clear()
                cmd = _peek_cmd(payload)
                if cmd == "g_kt" or (self.input_active and cmd is None):
                    if not self.input_active:
                        continue
                    try:
                        msg = W.mp_decode(payload)
                    except Exception:
                        msg = None
                    ev = parse_gkt(msg) if isinstance(msg, dict) else None
                    if ev is not None:
                        _push_input_event(ev)
                    continue
                resp_q.put_nowait(payload)
        except asyncio.CancelledError:
            pass

    def _drain(self):
        if self.resp_q is not None:
            while not self.resp_q.empty():
                try:
                    self.resp_q.get_nowait()
                except Exception:
                    break

    async def start_input(self):
        """进入按键定位：发 s_key_test(sw=1, gk=0)，300ms 内回 s_key_test / g_kt 或超时都算成功。"""
        global INPUT_SESSION, INPUT_SEQ
        if not self.connected:
            raise LinkLost(self.last_error or "未连接")
        self.input_active = True
        self.input_last_poll = time.monotonic()
        _bump_input_session()
        seq0 = INPUT_SEQ
        try:
            raw = await self.query(build_key_test(True, 0), timeout=0.35, cmd="s_key_test")
        except Exception:
            self.input_active = False
            raise
        if raw is not None:
            try:
                msg = W.mp_decode(raw)
            except Exception:
                msg = None
            if isinstance(msg, dict):
                m = msg.get("map")
                if isinstance(m, dict) and "sw" in m:
                    m = m.get("sw")
                elif isinstance(m, list) and m and isinstance(m[0], dict) and "sw" in m[0]:
                    m = m[0].get("sw")
                if isinstance(m, (int, float)) and not isinstance(m, bool) and m != 0:
                    self.input_active = False
                    _bump_input_session()
                    return {"ok": False, "rejected": True,
                            "error": "手柄拒绝了按键定位（s_key_test 返回非 0）"}
        self.input_last_poll = time.monotonic()
        return {"ok": True, "active": True, "session": INPUT_SESSION, "seq": seq0}

    async def stop_input(self):
        """退出按键定位：发 s_key_test(sw=0, gk=0)。超时也视为已退出（与官方一致）。"""
        self.input_active = False
        _bump_input_session()
        if self.connected:
            try:
                await self.query(build_key_test(False, 0), timeout=0.35, cmd="s_key_test")
            except Exception:
                pass
        return {"ok": True, "active": False}

    async def _send(self, payload: bytes):
        from winrt.windows.storage.streams import DataWriter
        frames = W.build_frames(payload, self.chunk)
        # AE41 是 Write Without Response（4 = WRITE_WITHOUT_RESPONSE）：
        # 对这类特征用 write_value_with_result_async 会一直等一个**永远不会来的**
        # Write Response，白等到 GATT 超时才算完 —— 这就是「读一条要 5~6 秒」的真凶。
        # App 那边同样不等响应（Android 对 WNR 特征立即回调 onCharacteristicWrite），
        # 所以它快。这里必须换成 write_value_async。
        props = int(getattr(self.rx, "characteristic_properties", 0) or 0)
        wnr = bool(props & 0x04)
        for i, f in enumerate(frames):
            if i:
                # WNR 没有流控，帧间留一点空，否则丢帧
                await asyncio.sleep(0.008 if wnr else 0.006)
            w = DataWriter()
            w.write_bytes(f)
            buf = w.detach_buffer()
            if wnr:
                await self.rx.write_value_async(buf)
            else:
                r = await self.rx.write_value_with_result_async(buf)
                if r.status != 0:
                    raise RuntimeError(f"写帧失败 status={r.status}")

    async def write_only(self, payload: bytes):
        """只发不等回包 —— 给 set_* 系列用。

        set_kb / set_gp / set_mouse / set_cs / set_sleep **固件一概不回包**
        （V1 协议实测，见 analysis/V1协议实测与改键说明.md）。以前网页端给它们
        设 6 秒超时等 ret_*，实际是白等到超时：改一张表 6 秒，改四张就半分钟。
        这里发完立刻返回，落盘情况由调用方回读确认。
        """
        if not self.connected:
            raise LinkLost(self.last_error or "未连接")
        async with self.lock:
            self._drain()
            try:
                await self._send(payload)
            except Exception as e:
                if _is_link_lost(e):
                    self._mark_lost(f"写命令时链路已断开（{type(e).__name__}）")
                    raise LinkLost(self.last_error) from e
                raise
            # WriteWithoutResponse 只保证「已交给控制器」，末帧还在空中；
            # 留一点空再让客户端回读，免得读到的还是旧值。
            await asyncio.sleep(0.05)

    def _alive(self) -> bool:
        """链路是否真的还在：读 BluetoothLEDevice.connection_status（1=已连接）。

        `self.connected` 只是我们自己记的标志，手柄突然关机 / 换档位 / 被经典蓝牙
        接管时它不会自己变 —— 于是就出现「网页显示已连接、一发命令就 500」。
        """
        try:
            return self.dev is not None and int(getattr(self.dev, "connection_status", 0)) == 1
        except Exception:
            return False

    def _mark_lost(self, why: str):
        self.connected = False
        self.last_error = why
        if self.input_active:
            self.input_active = False
            _bump_input_session()

    async def query(self, payload: bytes, timeout: float = 5.0, cmd: str | None = None):
        """发一条，收完整响应，返回 msgpack 原始字节（不含帧头）。超时返回 None。

        `cmd` 是期望的回包 cmd（ret_kb 之类）。给了就只认它 —— 上一条命令的
        迟到通知会在这条的超时窗口里冒出来，不校验就会被当成这条的答案，
        网页侧再校验一次就直接报「响应不匹配」，整栏读不出来。

        链路真断了（手柄关机 / 换档位）抛 LinkLost，让上层复位状态并触发重连；
        链路活着但设备没回包，仍然返回 None（正常超时）。
        """
        if not self.connected:
            raise LinkLost(self.last_error or "未连接")
        if cmd is None:
            cmd = _expect_resp(payload)
        loop = asyncio.get_event_loop()
        async with self.lock:
            self._drain()
            try:
                await self._send(payload)
            except Exception as e:
                if _is_link_lost(e):
                    self._mark_lost(f"写命令时链路已断开（{type(e).__name__}）")
                    raise LinkLost(self.last_error) from e
                raise
            deadline = loop.time() + timeout
            rq = self.resp_q
            while True:
                left = deadline - loop.time()
                if left <= 0:
                    # 没等到回包：如果是链路死了才没回，按断线处理，别只报超时
                    if not self._alive():
                        self._mark_lost("链路已断开（命令无响应，且设备已离线）")
                        raise LinkLost(self.last_error)
                    return None
                try:
                    payload = await asyncio.wait_for(rq.get(), left)
                except asyncio.TimeoutError:
                    if not self._alive():
                        self._mark_lost("链路已断开（命令无响应，且设备已离线）")
                        raise LinkLost(self.last_error)
                    return None
                if cmd is None or _peek_cmd(payload) == cmd:
                    self.last_error = None
                    return payload

    def close(self):
        self._release(close_dev=True)


# ---------------------------------------------------------------- 全局

LOOP = None
DEVICE = None
CONFIG = None
CONNECTING = False
RECOVERING = False            # 后台自动重连进行中
_CONNECT_LOCK = threading.Lock()   # 同一时间只允许一个连接任务（手动 / 自动）
RECOVER_SECONDS = 120.0       # 掉线后自动抢连的时长


def run_ble(coro, timeout=20.0):
    """从 HTTP 线程把协程投到主线程 loop 上执行。

    超时必须真的把协程取消掉。以前只写 fut.result(timeout)，超时只是这边不等了，
    协程还在 loop 里连、还攥着 BluetoothLEDevice，于是下一轮扫描/连接就撞车：
    明明换档换了地址，新地址死活连不上，等几分钟才偶然成功一次。
    """
    async def _guard():
        return await asyncio.wait_for(coro, timeout)

    fut = asyncio.run_coroutine_threadsafe(_guard(), LOOP)
    try:
        # 多给 6 秒余量，让 wait_for 自己先抛 TimeoutError（那条路能干净收尾）
        return fut.result(timeout + 6)
    except concurrent.futures.TimeoutError:
        fut.cancel()
        raise TimeoutError(f"BLE 操作超时（{timeout:.0f} 秒）")


# ---------------------------------------------------------------- HTTP

class Handler(SimpleHTTPRequestHandler):
    def __init__(self, *a, **kw):
        super().__init__(*a, directory=WEB_DIR, **kw)

    def log_message(self, fmt, *args):
        if "/api/" in (self.path or ""):
            sys.stderr.write("  %s %s\n" % (self.command, self.path))

    # ---------- 工具 ----------
    def _json(self, obj, code=200):
        body = json.dumps(obj, ensure_ascii=False).encode()
        self.send_response(code)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(body)

    def _read_json(self):
        n = int(self.headers.get("Content-Length") or 0)
        if not n:
            return {}
        try:
            return json.loads(self.rfile.read(n).decode("utf-8"))
        except Exception:
            return {}

    # ---------- 路由 ----------
    def do_GET(self):
        p = self.path.split("?")[0]
        if p == "/api/status":
            self._json(status())
            return
        if p == "/api/input/poll":
            from urllib.parse import urlparse, parse_qs
            qs = parse_qs(urlparse(self.path).query)
            try:
                session = int(qs["session"][0]) if "session" in qs else None
                after = int(qs.get("after", ["0"])[0] or 0)
                wait = min(5.0, max(0.05, float(qs.get("wait", ["1.5"])[0] or 1.5)))
            except ValueError:
                self._json({"error": "参数格式不对"}, 400)
                return
            d = DEVICE
            if d is not None and d.input_active and (session is None or session == INPUT_SESSION):
                d.input_last_poll = time.monotonic()
            deadline = time.monotonic() + wait
            with INPUT_COND:
                while True:
                    if session is not None and session != INPUT_SESSION:
                        break
                    if not (d is not None and d.input_active):
                        break
                    if any(e["seq"] > after for e in INPUT_EVENTS):
                        break
                    left = deadline - time.monotonic()
                    if left <= 0:
                        break
                    INPUT_COND.wait(left)
                evs = [e for e in INPUT_EVENTS if e["seq"] > after]
                sess = INPUT_SESSION
                seq = INPUT_SEQ
                active = bool(d is not None and d.input_active and session == sess)
            self._json({"ok": True, "active": active, "session": sess, "seq": seq, "events": evs})
            return
        super().do_GET()

    def do_POST(self):
        path = self.path.split("?")[0]
        try:
            if path == "/api/input/start":
                if not DEVICE or not DEVICE.connected:
                    self._json({"ok": False, "connected": False, "disconnected": True,
                                "error": "手柄未连接"})
                    return
                try:
                    r = run_ble(DEVICE.start_input(), 6)
                except LinkLost as e:
                    _start_recover()
                    self._json({"ok": False, "error": str(e), "disconnected": True,
                                "connected": False})
                    return
                self._json(r)
                return

            if path == "/api/input/stop":
                try:
                    r = run_ble(DEVICE.stop_input(), 6)
                except Exception as e:
                    r = {"ok": False, "active": False, "error": str(e)}
                self._json(r)
                return

            if path == "/api/send":
                q = self._read_json()
                hexstr = (q.get("hex") or "").strip()
                if not hexstr:
                    self._json({"error": "缺少 hex"}, 400)
                    return
                timeout = float(q.get("timeout") or 5.0)
                try:
                    payload = bytes.fromhex(hexstr.replace(" ", ""))
                except ValueError:
                    self._json({"error": "hex 格式不对"}, 400)
                    return
                # nowait：set_* 这类不回包的命令，发完就返回，别等整套超时
                if q.get("nowait"):
                    try:
                        run_ble(DEVICE.write_only(payload), timeout + 4)
                    except LinkLost as e:
                        _start_recover()
                        self._json({"error": str(e), "disconnected": True,
                                    "connected": False})
                        return
                    self._json({"ok": True, "nowait": True})
                    return
                try:
                    raw = run_ble(DEVICE.query(payload, timeout, q.get("cmd") or None), timeout + 4)
                except LinkLost as e:
                    # 链路断了：明确告诉网页「已断开」，顺手在后台开始抢连，
                    # 不要让异常冒成 HTTP 500（网页只会显示「本地桥返回 500」）。
                    _start_recover()
                    self._json({"error": str(e), "disconnected": True,
                                "connected": False})
                    return
                if raw is None:
                    self._json({"timeout": True})
                    return
                self._json({"payload": raw.hex()})
                return

            if path == "/api/connect":
                q = self._read_json()
                try:
                    wait = float(q.get("wait") or 0)
                except Exception:
                    wait = 0.0
                self._json(do_connect(wait))
                return

            if path == "/api/close":
                DEVICE.close()
                # 这是用户主动断开，不算掉线：清掉错误态，也不要触发自动重连
                DEVICE.last_error = None
                self._json({"ok": True})
                return

            self._json({"error": "未知接口"}, 404)
        except Exception as e:
            traceback.print_exc()
            self._json({"error": f"{type(e).__name__}: {e}"}, 500)


def status():
    d = DEVICE
    connected = bool(d and d.connected)
    # 自己记的标志可能已经过期（手柄关机 / 换档位）。这里顺手对一下真实链路，
    # 过期就直接复位，网页下次轮询就能看到「未连接」而不是假的已连接。
    alive = False
    if d is not None:
        alive = d._alive()
        if connected and not alive:
            d._mark_lost("链路已断开")
            connected = False
            _start_recover()      # 自动掉线就后台抢回，不用用户点
    return {
        "ok": True,
        "bridge": True,
        "build": BUILD_ID,
        "candidate": asdict(d.candidate) if d and d.candidate else None,
        "diagnostics": list(d.diagnostics) if d else [],
        "connecting": CONNECTING,
        "recovering": RECOVERING,
        "connected": connected,
        "alive": alive,
        "input_active": bool(d and d.input_active),
        "name": d.name if d else None,
        "addr": ((d.addr or None) if d else None),
        "battery": d.battery if d else None,
        "mtu": d.mtu if d else None,
        "chunk": d.chunk if d else None,
        "last_error": d.last_error if d else None,
        "trace": [[round(t, 3), b.hex()] for t, b in list(d.trace)[-14:]] if d else [],
    }


def do_connect(wait_sec: float = 0.0):
    """两轮连：第 1 轮只信缓存地址、只给 1 次机会；第 2 轮才真正扫描。

    以前是「缓存地址 ×3 次退避 → 再扫 5 秒 → 再 ×3 次」，地址一过期就要 13 秒
    才失败。地址过期之后再多试也没用，早点发现早点去扫。

    `wait_sec > 0` 时进入**抢连**模式：单轮只给 1 次机会快失败，然后每隔
    0.7 秒再来一轮，直到连上或超时。用于「你去断开经典蓝牙，我在这边等着抢」——
    Windows 会在你断开后很快把经典连接拉回去，慢一步就抢不到了。
    """
    if DEVICE.connected:
        return status()
    if not _CONNECT_LOCK.acquire(blocking=False):
        # 已经有人在连（手动点了连接 / 后台掉线重连），别重复开一轮
        return {"ok": True, "bridge": True, "connected": bool(DEVICE.connected),
                "connecting": True, "recovering": RECOVERING,
                "error": None, "note": "已有连接任务在进行中"}
    try:
        deadline = time.time() + max(0.0, wait_sec)
        quick = wait_sec > 0
        while True:
            r = _connect_once(quick=quick)
            if r.get("connected"):
                return r
            if time.time() >= deadline:
                return r
            time.sleep(0.7)
    finally:
        _CONNECT_LOCK.release()


def _connect_once(quick: bool = False):
    last = None
    # 先尝试历史身份；失败后扫描，再扫描一次处理重启。
    for round_index in range(3):
        fresh = round_index > 0
        try:
            candidates = run_ble(resolve_candidates(CONFIG.addr, fresh=fresh), 16)
        except Exception as e:
            last = e
            DEVICE.last_error = f'scan: {type(e).__name__}: {e}'
            continue
        for candidate in candidates:
            DEVICE.addr = candidate.addr
            DEVICE.candidate = candidate
            try:
                name = run_ble(DEVICE.connect(attempts=1, force_uncached=fresh), 45)
                _save_last_addr(candidate.addr)
                print(f'[桥] 已连接 {name} ({candidate.addr}) build={BUILD_ID}')
                return status()
            except Exception as e:
                last = e
                DEVICE.last_error = DEVICE.last_error or f'{type(e).__name__}: {e}'
                if candidate.source == 'cache':
                    _clear_last_addr()
                print(f'[桥] 候选连接失败 {candidate.addr}: {DEVICE.last_error}')
    error = (DEVICE.last_error or f'{type(last).__name__}: {last}') if last else '没有找到可连接的目标广播或历史身份'
    DEVICE.last_error = error
    return dict(ok=False, connected=False, error=error, build=BUILD_ID,
                diagnostics=list(DEVICE.diagnostics))


def _start_recover(seconds: float = RECOVER_SECONDS):
    """掉线后在后台自动抢连，不阻塞 HTTP —— 网页轮询 status 看到 connected 就直接可用。

    抢连场景（Switch 档 / 手柄刚重启）下链路要等几十秒才会放开，让用户手动反复点
    「连接」没有意义，交给这里后台循环试。
    """
    global RECOVERING
    if RECOVERING or CONNECTING or (DEVICE is not None and DEVICE.connected):
        return
    def run():
        global RECOVERING
        RECOVERING = True
        try:
            print(f"[桥] 链路断了，后台自动重连（最多 {seconds:.0f} 秒）")
            r = do_connect(seconds)
            if r.get("connected"):
                print(f"[桥] 自动重连成功：{r.get('name')} ({r.get('addr')})")
            else:
                print(f"[桥] 自动重连未成功：{r.get('error')}")
        except Exception as e:
            print(f"[桥] 自动重连异常：{type(e).__name__}: {e}")
        finally:
            RECOVERING = False
    threading.Thread(target=run, daemon=True, name="recover").start()


# ---------------------------------------------------------------- main

async def _input_watchdog():
    """兜底保护：网页崩溃/关页后若 15 秒没人来取输入，自动发 sw=0 退出测试态。"""
    while True:
        await asyncio.sleep(2.0)
        d = DEVICE
        if d is None or not d.input_active:
            continue
        if time.monotonic() - d.input_last_poll > 15.0:
            print("[桥] 按键定位超过 15 秒无轮询，自动退出按键测试态")
            try:
                await d.stop_input()
            except Exception:
                pass


async def _auto_connect():
    """启动时的自动连接，跑在 loop 里（不挡 HTTP 服务，网页能秒开）。

    直接复用 _connect_once —— 之前这里抄了一份同样的逻辑，两边的超时和
    失败处理不一致，改了一处另一处还是老毛病。
    """
    global CONNECTING
    CONNECTING = True
    try:
        r = await asyncio.to_thread(_connect_once)
        if not r.get("connected"):
            print(f"[桥] 启动时没连上：{r.get('error')}")
    except Exception as e:
        print(f"[桥] 自动连接异常：{type(e).__name__}: {e}")
    finally:
        CONNECTING = False
        if not DEVICE.connected:
            print("[桥] 启动时没连上，转后台重连")
            # 别停在这儿等用户点「连接」：手柄开机慢、切档后链路要放开，
            # 这些都得反复试几十秒。交给后台重连循环，网页轮询到 connected 就能用。
            _start_recover()


def main():
    global LOOP, DEVICE, CONFIG
    ap = argparse.ArgumentParser()
    ap.add_argument("--addr", default="auto",
                    help="auto = 每次按广播名扫描；也可写死 MAC")
    ap.add_argument("--port", type=int, default=8848)
    ap.add_argument("--chunk", type=int, default=DEFAULT_CHUNK)
    ap.add_argument("--no-auto", action="store_true", help="启动时不自动连手柄")
    ap.add_argument("--open", dest="open_browser", action="store_true", default=FROZEN,
                    help="起好之后打开浏览器（打包成 exe 时默认开）")
    ap.add_argument("--no-open", dest="open_browser", action="store_false")
    CONFIG = ap.parse_args()

    LOOP = asyncio.new_event_loop()
    asyncio.set_event_loop(LOOP)
    DEVICE = Device("", CONFIG.chunk)

    try:
        httpd = ThreadingHTTPServer(("127.0.0.1", CONFIG.port), Handler)
    except OSError as e:
        # 端口被占多半是已经开着一份了 —— 直接把网页打开，别报错退出
        print(f"[!] 端口 {CONFIG.port} 已被占用（{e}），可能已经开着一份，直接打开网页")
        import webbrowser
        webbrowser.open(f"http://127.0.0.1:{CONFIG.port}/keymap-new.html")
        return 0

    threading.Thread(target=httpd.serve_forever, daemon=True).start()
    url = f"http://127.0.0.1:{CONFIG.port}/keymap-new.html"
    print(f"[桥] build={BUILD_ID} started={time.strftime('%Y-%m-%d %H:%M:%S%z')} entry=bridge executable={sys.executable}")
    print(f"[桥] 网页：{url}")
    print(f"[桥] 状态：{url.replace('keymap.html', 'api/status')}")
    print("[桥] 关掉这个窗口即退出")

    # 连手柄放后台：以前是先连再起服务，扫描 + 重试的那十几秒里网页根本打不开
    if not CONFIG.no_auto:
        LOOP.create_task(_auto_connect())
    LOOP.create_task(_input_watchdog())

    if CONFIG.open_browser:
        import webbrowser
        threading.Timer(1.2, lambda: webbrowser.open(url)).start()

    try:
        LOOP.run_forever()
    except KeyboardInterrupt:
        print("\n[桥] 退出")
    finally:
        DEVICE.close()
        httpd.shutdown()
    return 0


if __name__ == "__main__":
    sys.exit(main())
