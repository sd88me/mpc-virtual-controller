#!/usr/bin/env python3
"""MPC Virtual Controller - a desktop remote for the MPC One / MPC One+ control surface.

Unofficial companion tool; not affiliated with or endorsed by Akai Professional / inMusic.

The panel is drawn with Pillow (crisp at any size / maximised / fullscreen), the MPC screen is
streamed live at full 1280x800 resolution and downscaled with Lanczos, and all controls are clickable:
hardware buttons, pads, Q-Link knobs with touch-note handling, the data dial, button LEDs, pad
colours, and the 4 Q-Link bank LEDs above the Q-LINK button.

Run: MPC Virtual Controller.exe [--host <mpc-address>] [--user root]
Standard library + Pillow (Tkinter).
"""
import argparse
import base64
import collections
import ctypes
import datetime
import hashlib
import http.server
import io
import json
import math
import ipaddress
import os
import queue
import re
import socket
import struct
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import tkinter as tk
from concurrent.futures import ThreadPoolExecutor
from tkinter import colorchooser, font as tkfont, messagebox

try:
    from PIL import Image, ImageDraw, ImageFont, ImageTk
    HAVE_PIL = True
    _LANCZOS = getattr(Image, "Resampling", Image).LANCZOS
except Exception:
    HAVE_PIL = False
    _LANCZOS = None

try:                         # MPC screen sharing (Remote Screen) and MP4 recording; optional modules
    import rscreen
    import recorder
except Exception:
    rscreen = recorder = None

if getattr(sys, "frozen", False):
    HERE = os.path.dirname(os.path.abspath(sys.executable))       # folder of the .exe
    _BUNDLE = getattr(sys, "_MEIPASS", HERE)                      # read-only resources inside the exe
else:
    HERE = os.path.dirname(os.path.abspath(__file__))
    _BUNDLE = HERE


def _res(name):
    """Read-only resource path: bundled copy when frozen, otherwise next to the script."""
    p = os.path.join(_BUNDLE, name)
    if os.path.exists(p):
        return p
    return os.path.join(HERE, name)


PROFILE_PATH = _res("buttons.conf")       # MPC One profile; other models use devices/<model>/buttons.conf
DEVICES_DIR = _res("devices")
MODELS = {"one": "MPC One / One+", "live3": "MPC Live III", "force": "Force"}
META_PATH = _res("profile_meta.json")
ICON_PATH = _res("mpc_icon.ico")
USBMON_BIN_PATH = _res("usbmon_reader")
BANK_STATE_PATH = os.path.join(HERE, "qlink_bank.txt")
PAD_STATE_PATH = os.path.join(HERE, "pad_colors.json")
LED_STATE_PATH = os.path.join(HERE, "button_leds.json")
USBMON_REMOTE_PATH = "/data/mpc-addins/remote/usbmon_reader"
CAPTURE_DIR = os.path.join(HERE, "captures")
CONFIG_PATH = os.path.join(HERE, "config.json")
MACROS_PATH = os.path.join(HERE, "macros.json")
REMOTE_PORT = 6720
OBS_PORT = 6721
ADDIN_FRESH_SECONDS = 240

SSH_OPTS = [
    "-o", "BatchMode=yes",
    "-o", "StrictHostKeyChecking=no",
    "-o", "UserKnownHostsFile=" + os.devnull,
    "-o", "ConnectTimeout=8",
    "-o", "ExitOnForwardFailure=yes",
    "-o", "ServerAliveInterval=15",
    "-o", "LogLevel=ERROR",
]

SSH_PROBE_OPTS = [
    "-o", "BatchMode=yes",
    "-o", "StrictHostKeyChecking=no",
    "-o", "UserKnownHostsFile=NUL",
    "-o", "ConnectTimeout=3",
    "-o", "LogLevel=ERROR",
]

APP_NAME = "MPC Virtual Controller"
APP_VERSION = "1.0.1"
WAVE_MAPPER = 0xFFFFFFFF
SCREEN_FULL_FPS = 8
SCREEN_FAST_FPS = 30
ADDIN_DEFAULT_MAX_FPS = 10


def screen_cap_warning(info):
    """Return (is_warning, text) for the Diagnostics screen-stream cap line.

    The add-in's /info JSON may include its effective max_fps. Older add-ins do
    not report it, so treat it as unknown and mention the default.
    """
    cap = None
    if isinstance(info, dict):
        raw = info.get("max_fps")
        if isinstance(raw, bool):
            raw = None
        try:
            cap = int(raw) if raw is not None else None
        except (TypeError, ValueError):
            cap = None
    if cap is None:
        return True, (
            "Screen stream: add-in /info does not report max_fps (older add-in; default is %d fps). "
            "Fast screen requests %d fps; set max_fps=%d in mpc_remote_addin.conf on the MPC and "
            "restart the MPC to unlock it."
            % (ADDIN_DEFAULT_MAX_FPS, SCREEN_FAST_FPS, SCREEN_FAST_FPS))
    if cap < SCREEN_FAST_FPS:
        return True, (
            "Screen stream: add-in max_fps=%d is below the %d fps Fast screen requests "
            "(Fast screen is limited to %d fps). Set max_fps=%d in mpc_remote_addin.conf on the "
            "MPC and restart the MPC."
            % (cap, SCREEN_FAST_FPS, cap, SCREEN_FAST_FPS))
    return False, "Screen stream: add-in max_fps=%d (Fast screen requests %d fps)." % (
        cap, SCREEN_FAST_FPS)

def screen_stream_error_notice(err):
    """Return (title, detail) for the message shown on the virtual touch screen while the add-in stream is down."""
    text = str(err).strip()
    low = text.lower()
    if "closed" in low or "ended" in low:
        return ("Screen stream closed", "The MPC closed the screen stream.\nRetrying...")
    if "short" in low or "incomplete" in low:
        return ("Incomplete screen frame", "The screen frame arrived incomplete.\nRetrying...")
    if "refused" in low or "not connected" in low:
        return ("Screen stream unavailable", "The MPC add-in did not accept the connection.\nRetrying...")
    return ("Screen stream unavailable", ((text + "\n") if text else "") + "Retrying...")


BG = "#101010"
TOOLBAR_BG = "#0b0b0b"
PANEL_BG = "#a51e25"
PANEL_EDGE = "#5e0e13"
BUTTON_LABEL_FG = "#fff3e9"
FG = "#e9e9e9"
DIM = "#b8b8b8"
ERR = "#ff7b7b"
GREEN = "#54d46a"
ACCENT = "#e07a00"

# Dialog and control chrome (matches the toolbar buttons)
CARD_BG = "#171a1f"
CARD_EDGE = "#2b3038"
FIELD_BG = "#0e1115"
FIELD_EDGE = "#343b45"
BTN_BG = "#1c1f24"
BTN_EDGE = "#363b44"
BTN_FG = "#e8e8e8"
MUTED = "#8d96a3"

# Panel skins (faceplate gradient top/bottom, outer outline, inner highlight, knob shadow,
# dial ring + ring outline). "red" = MPC One+ red, "blue" = MPC One Gen2 blue, "gold" = MPC gold.
SKINS = {
    "red": {
        "name": "MPC Red (One+)",
        "top": (181, 39, 47), "bottom": (133, 19, 26), "outline": (76, 10, 14),
        "inner": (210, 62, 70), "shadow": (82, 13, 17),
        "ring": (125, 19, 26), "ring_outline": (75, 10, 14),
        "label": (255, 243, 233),
    },
    "blue": {
        "name": "MPC One Gen2 Blue",
        "top": (43, 96, 190), "bottom": (22, 58, 128), "outline": (10, 28, 74),
        "inner": (100, 156, 235), "shadow": (16, 42, 96),
        "ring": (26, 66, 146), "ring_outline": (12, 32, 78),
        "label": (255, 243, 233),
    },
    "gold": {
        "name": "MPC Gold",
        "top": (206, 170, 86), "bottom": (150, 112, 42), "outline": (72, 50, 14),
        "inner": (245, 222, 152), "shadow": (104, 76, 26),
        "ring": (168, 126, 48), "ring_outline": (86, 60, 18),
        "label": (255, 243, 233),
    },
    "black": {
        "name": "MPC Black (One)",
        "top": (54, 56, 60), "bottom": (26, 27, 30), "outline": (8, 8, 10),
        "inner": (96, 100, 108), "shadow": (14, 14, 16),
        "ring": (50, 52, 56), "ring_outline": (14, 15, 17),
        "label": (243, 243, 240),
    },
    "renaissance": {
        "name": "MPC Renaissance",
        "top": (226, 224, 216), "bottom": (194, 191, 182), "outline": (108, 106, 98),
        "inner": (250, 249, 244), "shadow": (150, 148, 140),
        "ring": (168, 166, 158), "ring_outline": (92, 91, 86),
        "label": (52, 54, 58),
        "housing": ((96, 114, 130), (72, 88, 102), (44, 56, 66)),
    },
    "colorblind": {
        "name": "Colorblind-friendly (High Contrast)",
        "top": (31, 39, 58), "bottom": (12, 17, 28), "outline": (185, 200, 225),
        "inner": (92, 155, 245), "shadow": (4, 6, 12),
        "ring": (28, 42, 70), "ring_outline": (180, 195, 220),
        "label": (255, 236, 150),
        "housing": ((36, 42, 54), (10, 13, 20), (140, 155, 180)),
    },
    "cream": {
        "name": "Cream Retro (Live III)",
        "top": (236, 228, 208), "bottom": (214, 204, 180), "outline": (120, 110, 90),
        "inner": (250, 245, 230), "shadow": (168, 158, 134),
        "ring": (196, 186, 162), "ring_outline": (110, 100, 82),
        "label": (58, 54, 48),
        "sub": (120, 112, 98),          # Shift functions printed below the caps
        "grille": ((92, 88, 82), (70, 67, 62), (50, 48, 44)),
    },
}
SKIN_ORDER = ("red", "blue", "gold", "black", "renaissance", "colorblind", "cream")

DEFAULT_TRAIL_COLORS = {
    "screen": "#2fd8ff",      # computer touch on the MPC touchscreen
    "controls": "#ffb000",    # human clicks on the virtual panel
    "hardware": "#7dff6a",    # physical MPC controls
}
COLORBLIND_TRAIL_COLORS = {
    "screen": "#4da3ff",      # blue
    "controls": "#ffb000",    # amber
    "hardware": "#ffffff",    # white (no red/green hue reliance)
}


def _work_area(root=None):
    """Desktop work area in pixels (excludes the Windows taskbar), falling back to the full screen."""
    try:
        class _RECT(ctypes.Structure):
            _fields_ = [("left", ctypes.c_long), ("top", ctypes.c_long),
                        ("right", ctypes.c_long), ("bottom", ctypes.c_long)]
        r = _RECT()
        if ctypes.windll.user32.SystemParametersInfoW(0x0030, 0, ctypes.byref(r), 0):
            w, h = r.right - r.left, r.bottom - r.top
            if w > 0 and h > 0:
                return r.left, r.top, w, h
    except Exception:
        pass
    if root is not None:
        return 0, 0, root.winfo_screenwidth(), root.winfo_screenheight()
    return 0, 0, 1920, 1080


def _has_wide_layout(model):
    """The MPC One has a built-in wide layout; other models need devices/<model>/layout_wide.json."""
    return model == "one" or os.path.isfile(os.path.join(DEVICES_DIR, model, "layout_wide.json"))


def _main_window_geometry(root, wide=False, aspect=None):
    """Client size and position centred in the work area, leaving room for the frame/title bar."""
    wl, wt, ww, wh = _work_area(root)
    if wide and aspect:                  # a very wide panel: fit the height to it (toolbar + status bar)
        w = min(1900, max(760, ww - 40))
        h = min(wh - 90, max(560, int(w / aspect) + 110))
    elif wide:
        w, h = min(1900, max(760, ww - 40)), min(920, max(640, wh - 90))
    else:
        w, h = min(1120, max(760, ww - 40)), min(1040, max(680, wh - 70))
    outer_w, outer_h = w + 16, h + 34
    x = wl + max(0, (ww - outer_w) // 2)
    y = wt + max(0, (wh - outer_h) // 2)
    return "%dx%d+%d+%d" % (w, h, x, y)


_PAD_TRACE_PATH = os.environ.get("MVC_PAD_TRACE")


def _pad_trace(msg):
    path = _PAD_TRACE_PATH
    if not path:
        return
    try:
        with open(path, "a", encoding="utf-8") as f:
            f.write("%.3f %s\n" % (time.time(), msg))
    except Exception:
        pass


def _trail_color(value, default):
    """Validate a #RRGGBB trail colour; fall back to the default."""
    if isinstance(value, str) and re.fullmatch(r"#[0-9a-fA-F]{6}", value.strip()):
        return value.strip().lower()
    return default

DESIGN_W, DESIGN_H = 1000, 968            # default square faceplate design size (layouts set self.design_w/h)
SCREEN_RECT = (33.4, 80.4, 616.5, 385.3)   # square-layout screen area (defaults; runtime uses self.screen_rect)
# Q-Link bounds of the Baglama+ plugin page (order = bank 1..4); MPC draws the active bank in #ff7f00.
QLINK_BOUNDS = [
    (531, 109, 190, 318),
    (771, 109, 430, 318),
    (44, 456, 454, 140),
    (511, 456, 439, 140),
]

# Shared state names in buttons.conf: visual top-to-bottom hardware knob 1..4 maps to the MPC's
# reverse software numbering (top = software Q-Link 4 = CC 0x10 + touch note 0x54).
KNOB_NAMES = {0: "QLINK4", 1: "QLINK3", 2: "QLINK2", 3: "QLINK1"}
TOUCH_NAMES = {0: "QLINK4-TOUCH", 1: "QLINK3-TOUCH", 2: "QLINK2-TOUCH", 3: "QLINK1-TOUCH"}


def load_config():
    try:
        with open(CONFIG_PATH, encoding="utf-8") as f:
            cfg = json.load(f)
        return cfg if isinstance(cfg, dict) else {}
    except Exception:
        return {}


def save_config(cfg):
    try:
        with open(CONFIG_PATH, "w", encoding="utf-8") as f:
            json.dump(cfg, f, indent=1)
    except Exception:
        pass


def load_macros():
    """Load saved macros (list of {name, loop, steps}) from macros.json."""
    try:
        with open(MACROS_PATH, encoding="utf-8") as f:
            data = json.load(f)
    except Exception:
        return []
    items = data.get("macros", []) if isinstance(data, dict) else data
    out = []
    if not isinstance(items, list):
        return out
    for item in items:
        if not isinstance(item, dict) or not isinstance(item.get("name"), str):
            continue
        steps = []
        for st in item.get("steps", []):
            if isinstance(st, dict) and isinstance(st.get("type"), str):
                steps.append(dict(st))
        out.append({"name": item["name"], "loop": bool(item.get("loop", False)),
                    "steps": steps})
    return out


def save_macros(macros):
    try:
        with open(MACROS_PATH, "w", encoding="utf-8") as f:
            json.dump({"macros": macros}, f, indent=1)
    except Exception:
        pass


def _local_ipv4_prefixes():
    """Local /24 prefixes from this PC's IPv4 addresses (for the first-run MPC scan)."""
    ips = set()
    try:
        for info in socket.getaddrinfo(socket.gethostname(), None, socket.AF_INET):
            ips.add(info[4][0])
    except Exception:
        pass
    for target in ("10.255.255.255", "8.8.8.8"):
        s = None
        try:
            s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            s.settimeout(0.2)
            s.connect((target, 80))
            ips.add(s.getsockname()[0])
        except Exception:
            pass
        finally:
            try:
                s.close()
            except Exception:
                pass
    prefixes = set()
    for ip in ips:
        try:
            a = ipaddress.IPv4Address(ip)
        except Exception:
            continue
        if a.is_loopback or a.is_link_local or a.is_unspecified or a.is_multicast:
            continue
        prefixes.add(".".join(ip.split(".")[:3]))
    return sorted(prefixes)


def _probe_mpc_host(host, user="root"):
    """Return (host, hostname) if host answers SSH as root and has the MPC app, else None."""
    try:
        r = subprocess.run(
            ["ssh", *SSH_PROBE_OPTS, "%s@%s" % (user, host), "test -x /usr/bin/MPC && hostname"],
            capture_output=True, text=True, timeout=7, creationflags=_no_window())
        if r.returncode == 0:
            lines = (r.stdout or "").strip().splitlines()
            return (host, lines[0].strip() if lines else host)
    except Exception:
        pass
    return None


def discover_mpcs(progress=None):
    """Find MPCs on local /24 networks: SSH port open, root key login works, /usr/bin/MPC exists.

    Scans like MPC TOOLS' discover package: TCP-22 sweep first, then a short SSH probe.
    """
    prefixes = _local_ipv4_prefixes()
    hosts = ["%s.%d" % (p, i) for p in prefixes for i in range(1, 255)]
    if not hosts:
        return []

    def open22(host):
        try:
            with socket.create_connection((host, 22), timeout=0.25):
                return host
        except OSError:
            return None

    candidates = []
    with ThreadPoolExecutor(max_workers=64) as ex:
        for h in ex.map(open22, hosts):
            if h:
                candidates.append(h)
    if not candidates:
        return []
    if progress:
        try:
            progress("Checking %d SSH host%s..." % (len(candidates), "" if len(candidates) == 1 else "s"))
        except Exception:
            pass
    found = []
    with ThreadPoolExecutor(max_workers=min(16, len(candidates))) as ex:
        for r in ex.map(_probe_mpc_host, candidates):
            if r:
                found.append(r)
    found.sort(key=lambda x: (x[0], x[1]))
    return found


def ask_password(root, host, again=False):
    """The MPC's Remote Screen password (Preferences > Enhancements > Remote Screen), or None to cancel."""
    from tkinter import simpledialog
    try:
        return simpledialog.askstring(
            APP_NAME, "%sRemote Screen password of %s\n(on the MPC: Preferences > Enhancements > Remote Screen;"
            " leave empty if it has none):" % ("The MPC refused the password. " if again else "", host),
            show="*", parent=root)
    except Exception:
        return None


def remember_rscreen_password(host, password):
    """Keep a Remote Screen password only if the user chose to remember it (stored in config.json as plain text)."""
    cfg = load_config()
    saved = cfg.get("rscreen_passwords", {})
    if host in saved:                              # remembered before: keep it current
        saved[host] = password
        cfg["rscreen_passwords"] = saved
        save_config(cfg)


def ask_host(root, current=""):
    """First-run dialog: find MPCs on the network, or type an address; returns host or None."""
    dlg = tk.Toplevel(root)
    dlg.title(APP_NAME + " - Connect")
    dlg.configure(bg=BG)
    dlg.resizable(False, False)
    try:
        dlg.attributes("-topmost", True)
    except Exception:
        pass
    W, H = 540, 530
    wl, wt, ww, wh = _work_area(dlg)
    dlg.geometry("%dx%d+%d+%d" % (W, H, wl + max(0, (ww - W) // 2),
                                   wt + max(0, (wh - H - 34) // 3)))
    head = tk.Frame(dlg, bg=BG)
    head.pack(fill=tk.X, padx=20, pady=(18, 12))
    tk.Label(head, text="GET STARTED", bg=BG, fg=ACCENT,
             font=("Segoe UI", 8, "bold")).pack(anchor="w")
    tk.Label(head, text="Connect to your MPC", bg=BG, fg=FG,
             font=("Segoe UI", 15, "bold")).pack(anchor="w", pady=(1, 0))
    tk.Label(head, text="Find an MPC on your network or type its address.\n"
                        "The PC must be able to reach the MPC over SSH (see README).",
             bg=BG, fg=DIM, justify="left", font=("Segoe UI", 9)).pack(anchor="w", pady=(3, 0))

    var = tk.StringVar(value=current)
    result = {"host": None, "found": []}
    q = queue.Queue()
    state = {"closed": False, "scanning": False}

    # ---- Network scan card
    card, body = _ui_card(dlg, "Network scan", {"fill": "x", "padx": 20, "pady": (0, 10)})
    status_var = tk.StringVar(value="Looking for MPCs on your network...")
    tk.Label(body, textvariable=status_var, bg=CARD_BG, fg=ACCENT,
             font=("Segoe UI", 8), justify="left", wraplength=450).pack(anchor="w", pady=(0, 6))
    lb = tk.Listbox(body, height=4, bg=FIELD_BG, fg=FG, selectbackground=ACCENT,
                    selectforeground="#ffffff", relief=tk.FLAT, font=("Consolas", 9),
                    highlightthickness=1, highlightbackground=FIELD_EDGE,
                    activestyle="none", bd=0)
    lb.pack(fill=tk.X, pady=(0, 8))
    scan_btn = RoundButton(body, "Find my MPC", None, accent=True, bg=CARD_BG,
                           width=140, height=30)
    scan_btn.pack(anchor="w")

    # ---- Address card
    card, body = _ui_card(dlg, "MPC address", {"fill": "x", "padx": 20, "pady": (0, 10)})
    tk.Label(body, text="IP address or hostname", bg=CARD_BG, fg=FG,
             font=("Segoe UI", 9)).pack(anchor="w")
    ent = _ui_entry(body, var, width=32)
    ent.pack(fill=tk.X, pady=(6, 4), ipady=5)
    tk.Label(body, text="Saved in config.json next to the application.",
             bg=CARD_BG, fg=MUTED, font=("Segoe UI", 8)).pack(anchor="w")

    def pick(event=None):
        sel = lb.curselection()
        if sel and sel[0] < len(result["found"]):
            var.set(result["found"][sel[0]][0])

    def start_scan():
        if state["scanning"] or state["closed"]:
            return
        state["scanning"] = True
        scan_btn.set_enabled(False)
        scan_btn.set_text("Looking...")
        status_var.set("Scanning your network for MPCs...")

        def work():
            try:
                res = discover_mpcs()
            except Exception:
                res = []
            q.put(res)

        threading.Thread(target=work, daemon=True).start()

    def poll():
        if state["closed"]:
            return
        try:
            while True:
                res = q.get_nowait()
                state["scanning"] = False
                result["found"] = res
                scan_btn.set_enabled(True)
                scan_btn.set_text("Find my MPC")
                lb.delete(0, tk.END)
                for h, n in res:
                    lb.insert(tk.END, "%s  \u2014  %s" % (n or "MPC", h))
                if res:
                    status_var.set("Found %d MPC%s \u2014 select one or type an address." %
                                   (len(res), "" if len(res) == 1 else "s"))
                    if not var.get().strip():
                        lb.selection_set(0)
                        pick()
                else:
                    status_var.set("No MPC found. Check it is on, on the same network, with SSH enabled \u2014 or type its address.")
        except queue.Empty:
            pass
        try:
            dlg.after(120, poll)
        except Exception:
            pass

    def cancel(event=None):
        state["closed"] = True
        dlg.destroy()

    def do_scan():
        start_scan()
    scan_btn.command = do_scan

    def ok(event=None):
        h = var.get().strip()
        if h:
            result["host"] = h
            state["closed"] = True
            dlg.destroy()

    lb.bind("<<ListboxSelect>>", pick)
    lb.bind("<Double-Button-1>", lambda e: (pick(), ok()))

    footer = tk.Frame(dlg, bg=BG)
    footer.pack(side=tk.BOTTOM, fill=tk.X, padx=20, pady=(4, 16))
    RoundButton(footer, "Connect", ok, primary=True, bg=BG, width=112, height=32).pack(side=tk.RIGHT)
    RoundButton(footer, "Cancel", cancel, bg=BG, width=96, height=32).pack(side=tk.RIGHT, padx=(0, 8))
    ent.bind("<Return>", ok)
    dlg.bind("<Escape>", cancel)
    dlg.protocol("WM_DELETE_WINDOW", cancel)
    try:
        dlg.update_idletasks()
        dlg.grab_set()
    except Exception:
        pass
    ent.focus_set()
    dlg.after(120, poll)
    dlg.after(250, start_scan)
    root.wait_window(dlg)
    return result["host"]


def _no_window():
    return getattr(subprocess, "CREATE_NO_WINDOW", 0)


def _free_port():
    s = socket.socket()
    s.bind(("127.0.0.1", 0))
    port = s.getsockname()[1]
    s.close()
    return port


class AddinNeedsRestart(RuntimeError):
    """The remote add-in is installed on the MPC but not loaded; loading it restarts the MPC app."""


def addin_load_script(force=False):
    """Shell script run on the MPC to check/load the add-in.

    Adapted from PotentialBreakfast/mpc-tools addins.go (MIT): on stock firmware a temporary
    /run drop-in adds the add-ins to LD_PRELOAD and restarts the MPC app. On hakai firmware the
    remote add-in is put first and hakai_driver.so is left out: that driver intercepts the
    Private button port and breaks the MPC One+ hardware buttons (observed 2026-12-18).
    Without force it only restarts the app when it started < 240 s ago.
    """
    age_check = ""
    if not force:
        age_check = (
            'T=$(systemctl show acvs -p ActiveEnterTimestampMonotonic --value 2>/dev/null); '
            'G=$(awk -v t="${T:-0}" \'{printf "%%d", $1 - t/1000000}\' /proc/uptime); '
            'if [ "$G" -gt %d ]; then echo busy $G; exit 0; fi; ' % ADDIN_FRESH_SECONDS
        )
    return (
        'up() { cat /proc/net/tcp 2>/dev/null | grep -q \':1A40 00000000:0000 0A\'; }; '
        'if up; then echo running; exit 0; fi; '
        'A=/data/mpc-addins; [ -f $A/remote/mpc_remote_addin.so ] || { echo noaddin; exit 0; }; '
        + age_check +
        'D=/run/systemd/system/acvs.service.d; mkdir -p $D; '
        'if [ -e /run/hakai-gen1/lib/hakai_driver.so ] || ls /run/systemd/system/acvs.service.d/zz-hakai*.conf >/dev/null 2>&1; then '
        'H=$(ls /run/systemd/system/acvs.service.d/zz-hakai*.conf 2>/dev/null | head -n 1); HK=""; '
        'if [ -n "$H" ] && [ -f "$H" ]; then HK=$(grep -h \'^Environment=LD_PRELOAD=\' "$H" 2>/dev/null | tail -n 1 | cut -d= -f3-); fi; '
        'HKF=""; OLDIFS=$IFS; IFS=:; for p in $HK; do case "$p" in *hakai_driver.so*) ;; *) HKF="${HKF:+$HKF:}$p";; esac; done; IFS=$OLDIFS; '
        'CL="$A/remote/mpc_remote_addin.so${HKF:+:$HKF}"; '
        'rm -f $D/99-mpc-virtual-controller-addins.conf $D/zzz-test-nodriver.conf; '
        'printf \'[Service]\\nEnvironment=LD_PRELOAD=%s\\n\' "$CL" > $D/zzz-mpc-virtual-controller-addins.conf; '
        'else L=$(grep -h \'^Environment=LD_PRELOAD=\' /etc/systemd/system/acvs.service.d/90-mpc-addins.conf 2>/dev/null | tail -n 1 | cut -d= -f3-); '
        'if [ -z "$L" ]; then for f in filebrowser/mpc_filebrowser_addin.so remote/mpc_remote_addin.so skipback/libmpc_skipback.so; do '
        '[ -f $A/$f ] && L="$L${L:+:}$A/$f"; done; fi; '
        'E=$(grep \'^ExecStart=\' $(systemctl show acvs -p FragmentPath --value) | tail -n 1); '
        'printf \'[Service]\\nExecStart=\\n%s\\nEnvironment=LD_PRELOAD=%s\\n\' "$E" "$L" > $D/99-mpc-virtual-controller-addins.conf; fi; '
        'systemctl daemon-reload; systemctl restart acvs; '
        'i=0; while [ $i -lt 45 ]; do up && break; sleep 2; i=$((i+1)); done; '
        'if up; then echo loaded; else echo failed; journalctl -u acvs -b --no-pager 2>/dev/null | tail -n 15; fi'
    )


def parse_addin_result(stdout, stderr="", returncode=0):
    """Parse addin_load_script output -> (running|loaded|busy|noaddin|failed|sshfail, detail)."""
    out = (stdout or "").strip()
    if not out:
        return "sshfail", (stderr or "").strip() or ("ssh failed (%s)" % returncode)
    first, _, rest = out.partition("\n")
    word, _, detail = first.strip().partition(" ")
    if word in ("running", "loaded"):
        return word, ""
    if word == "busy":
        return "busy", detail.strip()
    if word == "noaddin":
        return "noaddin", ""
    if word == "failed":
        return "failed", rest.strip()
    return "sshfail", out


def check_or_load_addin(host, user="root", force=False, timeout=150.0):
    """Check the remote add-in on the MPC; auto-loads it if the MPC app just started (or force=True)."""
    argv = ["ssh", *SSH_OPTS, "%s@%s" % (user, host), addin_load_script(force)]
    try:
        r = subprocess.run(argv, capture_output=True, text=True, timeout=timeout,
                           creationflags=_no_window())
    except Exception as e:
        return "sshfail", str(e)
    return parse_addin_result(r.stdout, r.stderr, r.returncode)


class MPCConnection:
    """SSH tunnel + HTTP client for mpc-addin-remote."""

    def __init__(self, host, user="root", direct=False):
        self.host = host
        self.user = user
        self.direct = direct         # talk to host:6720 straight away (addin listening on the LAN), no SSH tunnel
        self.local_port = None
        self._ssh = None
        self._alive = False          # direct mode: last known reachability (updated by requests/probe)
        self._opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))

    def connect(self, force_addin=False):
        self.close()
        self._alive = False
        if self.direct:
            # the addin listens on the network (bind=0.0.0.0): plain HTTP to <host>:6720, no SSH tunnel
            self.local_port = REMOTE_PORT
            try:
                info = json.loads(self.get("/info", timeout=4.0))
                self._alive = True
                return info
            except Exception as e:
                self._alive = False
                self.local_port = None
                raise RuntimeError("No MPC Remote add-in answered at %s:%d (--direct needs bind=0.0.0.0 in its "
                                   "settings): %s" % (self.host, REMOTE_PORT, e))
        state, detail = check_or_load_addin(self.host, self.user, force=force_addin)
        if state == "busy":
            raise AddinNeedsRestart(
                "MPC Remote add-in isn't loaded on the MPC.\n\n"
                "Since the recent MPC firmware the MPC app may not load add-ins by itself. "
                "Load it now? This restarts the MPC app and drops any unsaved project \u2014 save your project first.")
        if state == "noaddin":
            raise RuntimeError("The mpc-addin-remote add-in isn't installed on the MPC.\n\n"
                               "Install it first (see README / mpc-addin-remote), then try again.")
        if state == "failed":
            raise RuntimeError("The MPC app restarted, but MPC Remote still didn't start.\n\n" + (detail or ""))
        if state == "sshfail":
            raise RuntimeError("Could not reach %s over SSH: %s" % (self.host, detail or "no reply"))
        return self._connect_tunnel()

    def _connect_tunnel(self):
        port = _free_port()
        argv = [
            "ssh", "-N", "-L", "127.0.0.1:%d:127.0.0.1:%d" % (port, REMOTE_PORT),
            *SSH_OPTS, "%s@%s" % (self.user, self.host),
        ]
        self._ssh = subprocess.Popen(
            argv, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
            stderr=subprocess.PIPE, creationflags=_no_window())
        self.local_port = port
        deadline = time.monotonic() + 12.0
        last = "no reply"
        while time.monotonic() < deadline:
            if self._ssh.poll() is not None:
                err = self._ssh.stderr.read().decode("utf-8", "replace") if self._ssh.stderr else ""
                code = self._ssh.returncode
                self.close()
                raise RuntimeError("SSH tunnel closed (%s). %s" % (code, err.strip()))
            try:
                info = json.loads(self.get("/info", timeout=1.5))
                return info
            except Exception as e:
                last = str(e)
                time.sleep(0.15)
        self.close()
        raise RuntimeError("Could not reach the MPC addin through SSH: %s" % last)

    def close(self):
        p = self._ssh
        self._ssh = None
        if p is not None:
            try:
                if p.poll() is None:
                    p.terminate()
                    try:
                        p.wait(timeout=2)
                    except subprocess.TimeoutExpired:
                        p.kill()
            except Exception:
                pass
            if p.stderr:
                try:
                    p.stderr.close()
                except Exception:
                    pass
        self.local_port = None
        self._alive = False

    def alive(self):
        if self.direct:
            return bool(self.local_port is not None and self._alive)
        return self._ssh is not None and self._ssh.poll() is None

    def probe(self, timeout=1.5):
        """Direct mode: check that the add-in still answers, updating alive()."""
        if not self.direct or not self.local_port:
            if self.direct:
                self._alive = False
            return False
        try:
            self.get("/info", timeout=timeout)
            self._alive = True
            return True
        except RuntimeError as e:
            # An HTTP error still means the add-in answered (e.g. an older add-in without /info).
            self._alive = str(e).startswith("HTTP ")
            return self._alive
        except Exception:
            self._alive = False
            return False

    def _request(self, path, data=None, headers=None, timeout=5.0):
        if not self.local_port:
            raise RuntimeError("not connected")
        url = "http://%s:%d%s" % (self.host if self.direct else "127.0.0.1", self.local_port, path)
        req = urllib.request.Request(url, data=data, headers=headers or {})
        try:
            with self._opener.open(req, timeout=timeout) as r:
                out = r.read().decode("utf-8", "replace")
            if self.direct:
                self._alive = True
            return out
        except urllib.error.HTTPError as e:
            if self.direct:
                self._alive = True          # the add-in answered, even if this route failed
            try:
                body = e.read().decode("utf-8", "replace").strip()
            finally:
                e.close()
            raise RuntimeError("HTTP %s: %s" % (e.code, body or e.reason))
        except urllib.error.URLError as e:
            if self.direct:
                self._alive = False
            raise RuntimeError(str(e.reason))
        except Exception:
            if self.direct:
                self._alive = False
            raise

    def get(self, path, timeout=5.0):
        return self._request(path, timeout=timeout)

    def post_json(self, path, obj, timeout=10.0):
        data = json.dumps(obj).encode("utf-8")
        out = self._request(path, data=data, headers={"Content-Type": "application/json"}, timeout=timeout)
        return json.loads(out)

    def list_buttons(self):
        return json.loads(self.get("/buttons"))

    def list_knobs(self):
        return json.loads(self.get("/knobs"))

    def button(self, name, hold=None, action=None):
        q = {"name": name}
        if action:
            q["action"] = action
        elif hold:
            q["hold"] = int(hold)
        return self.get("/button?" + urllib.parse.urlencode(q))

    def turn(self, name, steps):
        steps = int(steps)
        if not steps:
            return "ok"
        steps = max(-64, min(64, steps))
        return self.get("/turn?" + urllib.parse.urlencode({"name": name, "steps": steps}))

    def dial(self, delta):
        delta = max(-63, min(63, int(delta)))
        if not delta:
            return "ok"
        return self.get("/dial?" + urllib.parse.urlencode({"delta": delta}))

    def set_value(self, name, value):
        """An absolute controller (Force crossfader): the addin's /set (LED-hook build)."""
        return self.get("/set?" + urllib.parse.urlencode({"name": name, "value": max(0, min(127, int(value)))}))

    def touch_down(self, x, y):
        return self.get("/down?" + urllib.parse.urlencode({"x": int(x), "y": int(y)}))

    def touch_move(self, x, y):
        return self.get("/move?" + urllib.parse.urlencode({"x": int(x), "y": int(y)}))

    def touch_up(self):
        return self.get("/up")

    def mcp_call(self, tool, args, timeout=15.0):
        body = {"jsonrpc": "2.0", "id": 1, "method": "tools/call",
                "params": {"name": tool, "arguments": args}}
        res = self.post_json("/mcp", body, timeout=timeout)
        if "error" in res:
            raise RuntimeError(res["error"].get("message", str(res["error"])))
        result = res.get("result", {})
        texts = [c.get("text", "") for c in result.get("content", []) if c.get("type") == "text"]
        text = "\n".join(texts).strip()
        if result.get("isError"):
            raise RuntimeError(text or "MCP tool failed")
        return text

    def listen_controls(self, duration_ms):
        return self.mcp_call("button_listen", {"duration_ms": int(duration_ms)},
                             timeout=(duration_ms / 1000.0) + 15.0)

    def ssh_run(self, command, timeout=30.0):
        argv = ["ssh", *SSH_OPTS, "%s@%s" % (self.user, self.host), command]
        r = subprocess.run(argv, capture_output=True, text=True, timeout=timeout,
                           creationflags=_no_window())
        return (r.stdout or "") + (("\n[stderr]\n" + r.stderr) if r.stderr.strip() else "")

    def upload_profile(self, profile_path=None):
        PROFILE_PATH = profile_path or globals()["PROFILE_PATH"]
        if not os.path.exists(PROFILE_PATH):
            raise RuntimeError("buttons.conf is missing beside the script")
        remote = "/data/mpc-addins/remote/buttons.conf"
        base = ["-o", "BatchMode=yes", "-o", "StrictHostKeyChecking=no",
                "-o", "UserKnownHostsFile=" + os.devnull, "-o", "ConnectTimeout=8", "-o", "LogLevel=ERROR"]
        r = subprocess.run(["scp", *base, PROFILE_PATH, "%s@%s:%s.new" % (self.user, self.host, remote)],
                           capture_output=True, text=True, timeout=25, creationflags=_no_window())
        if r.returncode:
            raise RuntimeError("scp failed: " + (r.stderr or r.stdout).strip())
        r = subprocess.run(["ssh", *base, "%s@%s" % (self.user, self.host), "mv %s.new %s" % (remote, remote)],
                           capture_output=True, text=True, timeout=20, creationflags=_no_window())
        if r.returncode:
            raise RuntimeError("ssh mv failed: " + (r.stderr or r.stdout).strip())
        return "Uploaded buttons.conf (%d lines)." % sum(1 for _ in open(PROFILE_PATH, encoding="ascii"))


def _load_meta():
    try:
        with open(META_PATH, encoding="utf-8") as f:
            return json.load(f)
    except Exception:
        return {"buttons": {}, "curated": {}}


def _pretty(name):
    return name.replace("-", " ").title()


def capture_window_client(hwnd):
    """Capture a Windows window's client area to a PIL image (PrintWindow, works when covered)."""
    if not HAVE_PIL or os.name != "nt":
        return None
    try:
        from ctypes import wintypes
        user32 = ctypes.WinDLL("user32", use_last_error=True)
        gdi32 = ctypes.WinDLL("gdi32", use_last_error=True)
        user32.GetWindowDC.argtypes = [wintypes.HWND]
        user32.GetWindowDC.restype = wintypes.HDC
        user32.GetWindowRect.argtypes = [wintypes.HWND, ctypes.POINTER(wintypes.RECT)]
        user32.GetWindowRect.restype = wintypes.BOOL
        user32.GetClientRect.argtypes = [wintypes.HWND, ctypes.POINTER(wintypes.RECT)]
        user32.GetClientRect.restype = wintypes.BOOL
        user32.ClientToScreen.argtypes = [wintypes.HWND, ctypes.POINTER(wintypes.POINT)]
        user32.ClientToScreen.restype = wintypes.BOOL
        user32.PrintWindow.argtypes = [wintypes.HWND, wintypes.HDC, wintypes.UINT]
        user32.PrintWindow.restype = wintypes.BOOL
        user32.ReleaseDC.argtypes = [wintypes.HWND, wintypes.HDC]
        gdi32.CreateCompatibleDC.argtypes = [wintypes.HDC]
        gdi32.CreateCompatibleDC.restype = wintypes.HDC
        gdi32.CreateCompatibleBitmap.argtypes = [wintypes.HDC, ctypes.c_int, ctypes.c_int]
        gdi32.CreateCompatibleBitmap.restype = wintypes.HBITMAP
        gdi32.SelectObject.argtypes = [wintypes.HDC, wintypes.HGDIOBJ]
        gdi32.SelectObject.restype = wintypes.HGDIOBJ
        gdi32.DeleteObject.argtypes = [wintypes.HGDIOBJ]
        gdi32.DeleteDC.argtypes = [wintypes.HDC]
        gdi32.GetDIBits.argtypes = [wintypes.HDC, wintypes.HBITMAP, wintypes.UINT, wintypes.UINT,
                                    ctypes.c_void_p, ctypes.c_void_p, wintypes.UINT]

        wr = wintypes.RECT()
        if not user32.GetWindowRect(hwnd, ctypes.byref(wr)):
            return None
        w, h = wr.right - wr.left, wr.bottom - wr.top
        if w <= 0 or h <= 0:
            return None
        cr = wintypes.RECT()
        user32.GetClientRect(hwnd, ctypes.byref(cr))
        pt = wintypes.POINT(0, 0)
        user32.ClientToScreen(hwnd, ctypes.byref(pt))
        cx, cy = pt.x - wr.left, pt.y - wr.top
        cw, ch = cr.right - cr.left, cr.bottom - cr.top
        hdc_win = user32.GetWindowDC(hwnd)
        if not hdc_win:
            return None
        hdc_mem = gdi32.CreateCompatibleDC(hdc_win)
        hbmp = gdi32.CreateCompatibleBitmap(hdc_win, w, h)
        old = gdi32.SelectObject(hdc_mem, hbmp)
        try:
            user32.PrintWindow(hwnd, hdc_mem, 2)

            class BITMAPINFOHEADER(ctypes.Structure):
                _fields_ = [("biSize", wintypes.DWORD), ("biWidth", wintypes.LONG),
                            ("biHeight", wintypes.LONG), ("biPlanes", wintypes.WORD),
                            ("biBitCount", wintypes.WORD), ("biCompression", wintypes.DWORD),
                            ("biSizeImage", wintypes.DWORD), ("biXPelsPerMeter", wintypes.LONG),
                            ("biYPelsPerMeter", wintypes.LONG), ("biClrUsed", wintypes.DWORD),
                            ("biClrImportant", wintypes.DWORD)]

            class BITMAPINFO(ctypes.Structure):
                _fields_ = [("bmiHeader", BITMAPINFOHEADER), ("bmiColors", wintypes.DWORD * 3)]

            bmi = BITMAPINFO()
            bmi.bmiHeader.biSize = ctypes.sizeof(BITMAPINFOHEADER)
            bmi.bmiHeader.biWidth = w
            bmi.bmiHeader.biHeight = -h
            bmi.bmiHeader.biPlanes = 1
            bmi.bmiHeader.biBitCount = 32
            bmi.bmiHeader.biCompression = 0
            buf = ctypes.create_string_buffer(w * h * 4)
            gdi32.GetDIBits(hdc_mem, hbmp, 0, h, buf, ctypes.byref(bmi), 0)
        finally:
            gdi32.SelectObject(hdc_mem, old)
            gdi32.DeleteObject(hbmp)
            gdi32.DeleteDC(hdc_mem)
            user32.ReleaseDC(hwnd, hdc_win)
        im = Image.frombuffer("RGBA", (w, h), buf, "raw", "BGRA", 0, 1).convert("RGB")
        if cw > 0 and ch > 0 and 0 <= cx < w and 0 <= cy < h:
            im = im.crop((cx, cy, min(w, cx + cw), min(h, cy + ch)))
        return im
    except Exception:
        return None


def linkaudio_helper_source():
    """Path of the bundled Link Audio receiver executable (built from third_party/linkaudio)."""
    if getattr(sys, "frozen", False):
        p = os.path.join(_BUNDLE, "linkaudio-rx.exe")
        if os.path.exists(p):
            return p
    p = os.path.join(HERE, "third_party", "linkaudio", "bin", "linkaudio-rx.exe")
    return p if os.path.exists(p) else None


def linkaudio_remote_helper_path():
    """Path of the armv7 Linux receiver uploaded to the MPC for NAT/VM networks."""
    if getattr(sys, "frozen", False):
        p = os.path.join(_BUNDLE, "linkaudio-rx-armv7")
        if os.path.exists(p):
            return p
    p = os.path.join(HERE, "third_party", "linkaudio", "bin", "linkaudio-rx-armv7")
    return p if os.path.exists(p) else None


REMOTE_LINK_AUDIO_PATH = "/tmp/mvc-linkaudio-rx-armv7"


def asio_helper_path():
    """Path of the bundled ASIO output helper executable."""
    p = _res("asio_out.exe")
    if os.path.exists(p):
        return p
    p = os.path.join(HERE, "third_party", "asio", "bin", "asio_out.exe")
    return p if os.path.exists(p) else None


def list_asio_devices():
    """Installed ASIO drivers as [(registry name, CLSID string)] from HKLM\\SOFTWARE\\ASIO."""
    if sys.platform != "win32":
        return []
    try:
        import winreg
    except Exception:
        return []
    out = []
    try:
        root = winreg.OpenKey(winreg.HKEY_LOCAL_MACHINE, r"SOFTWARE\ASIO", 0,
                              winreg.KEY_READ | winreg.KEY_WOW64_64KEY)
    except OSError:
        return []
    try:
        i = 0
        while True:
            try:
                name = winreg.EnumKey(root, i)
            except OSError:
                break
            i += 1
            try:
                k = winreg.OpenKey(root, name)
                clsid = str(winreg.QueryValueEx(k, "CLSID")[0] or "").strip()
                winreg.CloseKey(k)
            except OSError:
                continue
            if clsid:
                out.append((name, clsid))
    finally:
        try:
            winreg.CloseKey(root)
        except Exception:
            pass
    return sorted(out, key=lambda x: x[0].lower())


def resolve_asio_device(name):
    """CLSID string for a saved ASIO driver registry name, or ''."""
    if not name:
        return ""
    for dev_name, clsid in list_asio_devices():
        if dev_name == name:
            return clsid
    return ""


def audio_device_label(value):
    """Human-readable output name for status text."""
    value = value or ""
    if value.startswith("asio:"):
        return "ASIO " + value[5:]
    if value:
        return value
    return "the Windows default output"


def linkaudio_helper_path():
    """Stable path for linkaudio-rx.exe (same path each run, so Windows Firewall asks once)."""
    src = linkaudio_helper_source()
    if not src:
        return None
    if not getattr(sys, "frozen", False):
        return src
    try:
        blob = open(src, "rb").read()
        digest = hashlib.sha256(blob).hexdigest()[:8]
        base = os.environ.get("LOCALAPPDATA") or os.path.expanduser("~/.cache")
        folder = os.path.join(base, "MPC Virtual Controller")
        os.makedirs(folder, exist_ok=True)
        dst = os.path.join(folder, "linkaudio-rx.exe")
        try:
            if os.path.exists(dst) and open(dst, "rb").read() == blob:
                return dst
            with open(dst, "wb") as f:
                f.write(blob)
            return dst
        except OSError:
            alt = os.path.join(folder, "linkaudio-rx-%s.exe" % digest)
            if not os.path.exists(alt):
                with open(alt, "wb") as f:
                    f.write(blob)
            return alt
    except Exception:
        return None


class LinkAudioReceiver:
    """Run linkaudio-rx (GPL helper) and fan its PCM records out to local /audio/stream clients."""

    REMOTE_RETRY_MIN = 2.0
    REMOTE_RETRY_MAX = 15.0

    def __init__(self, remote_host=None, remote_user="root"):
        self._lock = threading.Lock()
        self._subs = set()
        self._proc = None
        self._stop = False
        self._channels = []
        self._current = ""
        self.peers = 0
        self.source = ""
        self.rate = 0
        self.nch = 0
        self.last_audio = 0.0
        self.remote_host = remote_host
        self.remote_user = remote_user or "root"
        self.via = "local"
        self.remote_error = ""
        self._watchdog_started = False
        self._local_ok_since = 0.0
        self._fallback_retry_at = 0.0
        self._local_retry_at = 0.0
        self._retry_delay = self.REMOTE_RETRY_MIN
        self._deploying = False

    @staticmethod
    def pick_channel(channels):
        """Pick MPC Main from Akai MPC, else a channel with Main in its name, else the first."""
        for c in channels:
            if "akai" in c[1].lower() and "mpc" in c[2].lower():
                return c[0]
        for c in channels:
            if "main" in c[2].lower():
                return c[0]
        return channels[0][0] if channels else ""

    def subscribe(self):
        q = queue.Queue(maxsize=256)      # ~0.7 s at 44.1 kHz stereo; the player trims tighter
        with self._lock:
            self._subs.add(q)
            self._ensure_started_locked()
            self._ensure_watchdog_locked()
        return q

    def unsubscribe(self, q):
        with self._lock:
            self._subs.discard(q)

    def status(self):
        with self._lock:
            return {"running": self._proc is not None and self._proc.poll() is None,
                    "peers": self.peers, "source": self.source, "channels": len(self._channels),
                    "rate": self.rate, "nch": self.nch, "via": self.via,
                    "remote_error": self.remote_error}

    def _ensure_started_locked(self):
        if self._proc is not None and self._proc.poll() is None:
            return
        exe = linkaudio_helper_path()
        if not exe:
            return
        try:
            p = subprocess.Popen([exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                 stderr=subprocess.PIPE, creationflags=_no_window())
        except Exception:
            return
        self._proc = p
        self.via = "local"
        self._current = ""
        self._local_ok_since = time.monotonic()
        self._fallback_retry_at = 0.0
        self._local_retry_at = 0.0
        self._retry_delay = self.REMOTE_RETRY_MIN
        threading.Thread(target=self._read_status, args=(p,), daemon=True).start()
        threading.Thread(target=self._read_audio, args=(p,), daemon=True).start()

    def _ensure_watchdog_locked(self):
        if self._watchdog_started or not self.remote_host or self._stop:
            return
        self._watchdog_started = True
        if not self._local_ok_since:
            self._local_ok_since = time.monotonic()
        threading.Thread(target=self._remote_watchdog, daemon=True).start()

    def _remote_ssh_target(self):
        return "%s@%s" % (self.remote_user or "root", self.remote_host)

    def _launch_remote_receiver(self):
        """Upload/run the armv7 receiver on the MPC; used when local LAN multicast sees no peers."""
        if not self.remote_host:
            return None
        src = linkaudio_remote_helper_path()
        if not src:
            self.remote_error = "MPC-side receiver helper is missing"
            return None
        try:
            local_size = os.path.getsize(src)
        except Exception:
            return None
        target = self._remote_ssh_target()
        try:
            cmd = ("echo ARCH:$(uname -m); echo SEND:$(pidof mpcLinkAudio 2>/dev/null); "
                   "echo SIZE:$(stat -c %%s %s 2>/dev/null || echo 0)" % REMOTE_LINK_AUDIO_PATH)
            r = subprocess.run(["ssh", *SSH_OPTS, target, cmd], capture_output=True,
                               timeout=12, creationflags=_no_window())
            text = (r.stdout or b"").decode("utf-8", "replace")
            info = {}
            for line in text.splitlines():
                if ":" in line:
                    k, v = line.split(":", 1)
                    info[k.strip()] = v.strip()
            arch = info.get("ARCH", "")
            if not (arch.startswith("armv7") or arch.startswith("armv8l")):
                self.remote_error = "MPC-side receiver needs an armv7 MPC (found %s)" % (arch or "unknown")
                return None
            if not info.get("SEND"):
                self.remote_error = "MPC LINK AUDIO is not running on the MPC"
                return None
            if info.get("SIZE") != str(local_size):
                with open(src, "rb") as f:
                    blob = f.read()
                up = subprocess.run(["ssh", *SSH_OPTS, target,
                                     "cat > %s && chmod +x %s" % (REMOTE_LINK_AUDIO_PATH, REMOTE_LINK_AUDIO_PATH)],
                                    input=blob, capture_output=True, timeout=45,
                                    creationflags=_no_window())
                if up.returncode != 0:
                    self.remote_error = "could not upload the MPC-side receiver"
                    return None
            return subprocess.Popen(["ssh", *SSH_OPTS, target, "exec " + REMOTE_LINK_AUDIO_PATH],
                                    stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                    stderr=subprocess.PIPE, creationflags=_no_window())
        except Exception as e:
            self.remote_error = "MPC-side receiver failed: %s" % e
            return None

    def _supervise_relay(self):
        """One watchdog pass: restart a dead local helper, fall back, or reconnect the remote relay."""
        now = time.monotonic()
        with self._lock:
            if self._stop or self._deploying:
                return
            p = self._proc
            alive = p is not None and p.poll() is None
            if self.via == "remote":
                if alive or now < self._fallback_retry_at:
                    return
                # The SSH relay or its remote receiver exited: relaunch it below.
                self._deploying = True
            else:
                if not alive:
                    # The local helper exited: restart it on a short delay.
                    if now >= self._local_retry_at:
                        self._local_retry_at = now + 2.0
                        self._ensure_started_locked()
                    return
                if self.peers > 0 or self._channels:
                    self._local_ok_since = now
                    return
                if now < self._fallback_retry_at or now - self._local_ok_since < 5.0:
                    return
                self._deploying = True
        err = None
        try:
            new_p = self._launch_remote_receiver()
        except Exception as e:
            new_p = None
            err = str(e)
        old = None
        with self._lock:
            self._deploying = False
            if new_p is None:
                if err:
                    self.remote_error = "MPC-side receiver failed: %s" % err
                delay = self._retry_delay
                self._fallback_retry_at = time.monotonic() + delay
                self._retry_delay = min(self.REMOTE_RETRY_MAX, delay * 2.0)
                return
            if self._stop:
                try:
                    new_p.terminate()
                except Exception:
                    pass
                return
            old = self._proc
            self._proc = new_p
            self.via = "remote"
            self.remote_error = ""
            self._channels = []
            self._current = ""
            self.peers = 0
            self.source = ""
            self.rate = 0
            self.nch = 0
            self._fallback_retry_at = 0.0
            self._local_retry_at = 0.0
            self._retry_delay = self.REMOTE_RETRY_MIN
        if old is not None and old is not new_p:
            try:
                self._send(old, "quit")
            except Exception:
                pass
            try:
                if old.poll() is None:
                    old.terminate()
            except Exception:
                pass
            self._dispose_proc(old)
        threading.Thread(target=self._read_status, args=(new_p,), daemon=True).start()
        threading.Thread(target=self._read_audio, args=(new_p,), daemon=True).start()

    def _remote_watchdog(self):
        while not self._stop:
            time.sleep(0.5)
            try:
                self._supervise_relay()
            except Exception as e:
                with self._lock:
                    self._deploying = False
                    self.remote_error = "MPC-side receiver failed: %s" % e
                time.sleep(1.0)

    @staticmethod
    def _dispose_proc(p):
        if p is None:
            return
        for f in (getattr(p, "stdin", None), getattr(p, "stdout", None), getattr(p, "stderr", None)):
            if f is not None:
                try:
                    f.close()
                except Exception:
                    pass

    def _send(self, p, line):
        try:
            p.stdin.write((line + "\n").encode("ascii"))
            p.stdin.flush()
        except Exception:
            pass

    @staticmethod
    def _read_exact(f, n):
        buf = bytearray()
        while len(buf) < n:
            chunk = f.read(n - len(buf))
            if not chunk:
                return None
            buf.extend(chunk)
        return bytes(buf)

    def _read_status(self, p):
        in_list = False
        chans = []
        try:
            while not self._stop:
                raw = p.stderr.readline()
                if not raw:
                    break
                if p is not self._proc:
                    break
                line = raw.decode("utf-8", "replace").strip()
                if line.startswith("peers "):
                    try:
                        self.peers = int(line.split(None, 1)[1])
                    except Exception:
                        pass
                elif line == "chs":
                    in_list = True
                    chans = []
                elif in_list and line.startswith("ch "):
                    parts = line[3:].split("\t")
                    if len(parts) >= 3:
                        chans.append((parts[0].strip(), parts[1].strip(), parts[2].strip()))
                elif line == "end":
                    in_list = False
                    self._channels = chans
                    pick = self.pick_channel(chans)
                    if pick and pick != self._current:
                        self._current = pick
                        self._send(p, "sub " + pick)
                        self.source = next(("%s - %s" % (c[1], c[2]) for c in chans if c[0] == pick), pick)
                    elif not pick and self._current:
                        self._current = ""
                        self.source = ""
                        self._send(p, "off")
                elif line.startswith("sub "):
                    self._current = line[4:].strip()
        except Exception:
            pass

    def _read_audio(self, p):
        out = p.stdout
        try:
            while not self._stop:
                hdr = self._read_exact(out, 16)
                if hdr is None:
                    break
                if p is not self._proc:
                    break
                if hdr[0:2] != b"LA":
                    continue
                nch = hdr[2]
                frames = struct.unpack_from("<H", hdr, 4)[0]
                rate = struct.unpack_from("<I", hdr, 8)[0]
                size = nch * frames * 2
                if size > 4 * 1024 * 1024:
                    break
                payload = self._read_exact(out, size) if size else b""
                if payload is None:
                    break
                rec = hdr + payload
                with self._lock:
                    self.rate, self.nch = rate, nch
                    self.last_audio = time.monotonic()
                    subs = list(self._subs)
                for q in subs:
                    try:
                        q.put_nowait(rec)
                    except queue.Full:
                        try:
                            q.get_nowait()
                            q.put_nowait(rec)
                        except Exception:
                            pass
        except Exception:
            pass

    def close(self):
        self._stop = True
        p = self._proc
        self._proc = None
        if p is not None:
            try:
                self._send(p, "quit")
            except Exception:
                pass
            try:
                p.terminate()
                p.wait(timeout=2)
            except Exception:
                try:
                    p.kill()
                except Exception:
                    pass
        self._dispose_proc(p)


class _WAVEFORMATEX(ctypes.Structure):
    _pack_ = 1
    _fields_ = [
        ("wFormatTag", ctypes.c_uint16),
        ("nChannels", ctypes.c_uint16),
        ("nSamplesPerSec", ctypes.c_uint32),
        ("nAvgBytesPerSec", ctypes.c_uint32),
        ("nBlockAlign", ctypes.c_uint16),
        ("wBitsPerSample", ctypes.c_uint16),
        ("cbSize", ctypes.c_uint16),
    ]


class _WAVEHDR(ctypes.Structure):
    _fields_ = [
        ("lpData", ctypes.c_void_p),
        ("dwBufferLength", ctypes.c_uint32),
        ("dwBytesRecorded", ctypes.c_uint32),
        ("dwUser", ctypes.c_size_t),
        ("dwFlags", ctypes.c_uint32),
        ("dwLoops", ctypes.c_uint32),
        ("lpNext", ctypes.c_void_p),
        ("reserved", ctypes.c_size_t),
    ]


class _WAVEOUTCAPSW(ctypes.Structure):
    _fields_ = [
        ("wMid", ctypes.c_uint16),
        ("wPid", ctypes.c_uint16),
        ("vDriverVersion", ctypes.c_uint32),
        ("szPname", ctypes.c_wchar * 32),
        ("dwFormats", ctypes.c_uint32),
        ("wChannels", ctypes.c_uint16),
        ("wReserved1", ctypes.c_uint16),
        ("dwSupport", ctypes.c_uint32),
    ]


_WINMM = None
_WINMM_ERROR = None


def _load_winmm():
    global _WINMM, _WINMM_ERROR
    if _WINMM is not None or _WINMM_ERROR:
        return _WINMM
    try:
        w = ctypes.WinDLL("winmm")
        u32 = ctypes.c_uint32
        w.waveOutOpen.argtypes = [ctypes.POINTER(ctypes.c_void_p), ctypes.c_uint,
                                  ctypes.POINTER(_WAVEFORMATEX), ctypes.c_void_p,
                                  ctypes.c_void_p, ctypes.c_uint]
        w.waveOutOpen.restype = ctypes.c_uint
        w.waveOutPrepareHeader.argtypes = [ctypes.c_void_p, ctypes.POINTER(_WAVEHDR), ctypes.c_uint]
        w.waveOutPrepareHeader.restype = ctypes.c_uint
        w.waveOutWrite.argtypes = [ctypes.c_void_p, ctypes.POINTER(_WAVEHDR), ctypes.c_uint]
        w.waveOutWrite.restype = ctypes.c_uint
        w.waveOutUnprepareHeader.argtypes = [ctypes.c_void_p, ctypes.POINTER(_WAVEHDR), ctypes.c_uint]
        w.waveOutUnprepareHeader.restype = ctypes.c_uint
        w.waveOutReset.argtypes = [ctypes.c_void_p]
        w.waveOutReset.restype = ctypes.c_uint
        w.waveOutClose.argtypes = [ctypes.c_void_p]
        w.waveOutClose.restype = ctypes.c_uint
        w.waveOutSetVolume.argtypes = [ctypes.c_void_p, u32]
        w.waveOutSetVolume.restype = ctypes.c_uint
        w.waveOutGetNumDevs.argtypes = []
        w.waveOutGetNumDevs.restype = ctypes.c_uint
        w.waveOutGetDevCapsW.argtypes = [ctypes.c_uint, ctypes.c_void_p, ctypes.c_uint]
        w.waveOutGetDevCapsW.restype = ctypes.c_uint
        _WINMM = w
    except Exception as e:
        _WINMM_ERROR = str(e)
    return _WINMM


def list_waveout_devices():
    """Names of the Windows waveOut output devices, in device-index order."""
    w = _load_winmm()
    if w is None:
        return []
    try:
        count = int(w.waveOutGetNumDevs())
    except Exception:
        return []
    names = []
    for i in range(max(0, count)):
        caps = _WAVEOUTCAPSW()
        try:
            rc = w.waveOutGetDevCapsW(i, ctypes.byref(caps), ctypes.sizeof(caps))
        except Exception:
            continue
        if rc == 0:
            name = caps.szPname.strip()
            if name:
                names.append(name)
    return names


def resolve_waveout_device(name):
    """waveOut device index for a saved device name; WAVE_MAPPER when default/absent."""
    if not name:
        return WAVE_MAPPER
    names = list_waveout_devices()
    try:
        return names.index(name)
    except ValueError:
        return WAVE_MAPPER


class _WinWaveStream:
    """Stream 16-bit PCM to a Windows waveOut output device."""

    WHDR_DONE = 0x00000001
    CALLBACK_NULL = 0x00000000
    WAVE_MAPPER = WAVE_MAPPER

    def __init__(self, device=""):
        self.device = device or ""
        self.handle = None
        self.pending = []
        self.buffer = bytearray()
        self.nch = 0
        self.rate = 0
        self.error = None
        self.chunks = 0
        self.last_write = 0.0
        self.target = 0
        self.chunk_ms = 0.0
        self.play_end = 0.0

    def _open(self, nch, rate):
        w = _load_winmm()
        if w is None:
            self.error = _WINMM_ERROR or "winmm unavailable"
            return
        h = ctypes.c_void_p()
        fmt = _WAVEFORMATEX()
        fmt.wFormatTag = 1  # WAVE_FORMAT_PCM
        fmt.nChannels = nch
        fmt.nSamplesPerSec = rate
        fmt.wBitsPerSample = 16
        fmt.nBlockAlign = nch * 2
        fmt.nAvgBytesPerSec = rate * fmt.nBlockAlign
        fmt.cbSize = 0
        dev_id = resolve_waveout_device(self.device)
        rc = w.waveOutOpen(ctypes.byref(h), dev_id, ctypes.byref(fmt), None, None, self.CALLBACK_NULL)
        if rc != 0:
            self.error = "waveOutOpen failed (code %d)" % rc
            return
        self.handle = h
        self.nch, self.rate = nch, rate
        self.target = max(nch * 2 * 32, int(rate * nch * 2 * 0.04))
        self.target -= self.target % (nch * 2)
        if self.target < nch * 2:
            self.target = nch * 2
        self.chunk_ms = self.target * 1000.0 / float(rate * nch * 2)
        self.play_end = 0.0
        self.buffer.clear()
        self.error = None

    def _reap(self):
        if self.handle is None:
            return
        w = _WINMM
        keep = []
        for hdr, buf, end in self.pending:
            if hdr.dwFlags & self.WHDR_DONE:
                try:
                    w.waveOutUnprepareHeader(self.handle, ctypes.byref(hdr), ctypes.sizeof(hdr))
                except Exception:
                    pass
            else:
                keep.append((hdr, buf, end))
        self.pending = keep

    def _write_chunk(self, chunk, stop):
        w = _WINMM
        self._reap()
        while len(self.pending) >= 4:
            if stop.is_set():
                return
            time.sleep(0.004)
            self._reap()
        if stop.is_set() or self.handle is None or w is None:
            return
        try:
            buf = ctypes.create_string_buffer(chunk, len(chunk))
            hdr = _WAVEHDR()
            hdr.lpData = ctypes.cast(buf, ctypes.c_void_p)
            hdr.dwBufferLength = len(chunk)
            rc = w.waveOutPrepareHeader(self.handle, ctypes.byref(hdr), ctypes.sizeof(hdr))
            if rc != 0:
                self.error = "waveOutPrepareHeader failed (code %d)" % rc
                return
            rc = w.waveOutWrite(self.handle, ctypes.byref(hdr), ctypes.sizeof(hdr))
            if rc != 0:
                self.error = "waveOutWrite failed (code %d)" % rc
                try:
                    w.waveOutUnprepareHeader(self.handle, ctypes.byref(hdr), ctypes.sizeof(hdr))
                except Exception:
                    pass
                return
            now = time.monotonic()
            start = max(now, self.play_end)
            self.play_end = start + self.chunk_ms / 1000.0
            self.pending.append((hdr, buf, self.play_end))
            self.chunks += 1
            self.last_write = now
        except Exception as e:
            self.error = "waveOut error: %s" % e

    def queued_ms(self):
        """Estimated audio currently buffered between arriving records and the speaker."""
        now = time.monotonic()
        q = max(0.0, self.play_end - now) * 1000.0
        if self.rate and self.nch:
            q += len(self.buffer) * 1000.0 / float(self.rate * self.nch * 2)
        return q

    def feed_record(self, rec, stop):
        if len(rec) < 16 or rec[:2] != b"LA":
            return
        nch = rec[2]
        frames = struct.unpack_from("<H", rec, 4)[0]
        rate = struct.unpack_from("<I", rec, 8)[0]
        size = nch * frames * 2
        if nch < 1 or rate < 8000 or size <= 0 or len(rec) < 16 + size:
            return
        payload = rec[16:16 + size]
        if nch > 2:
            # Keep the first two channels (Link Audio Main is stereo).
            try:
                arr = struct.unpack("<%dh" % (nch * frames), payload)
                out = []
                for i in range(0, len(arr), nch):
                    out.append(arr[i])
                    out.append(arr[i + 1])
                payload = struct.pack("<%dh" % len(out), *out)
                nch = 2
            except Exception:
                return
        if self.handle is None or self.nch != nch or self.rate != rate:
            self.close()
            self._open(nch, rate)
            if self.handle is None:
                return
        self.buffer.extend(payload)
        block = nch * 2
        while len(self.buffer) >= self.target:
            cut = self.target - (self.target % block)
            if cut <= 0:
                cut = self.target
            chunk = bytes(self.buffer[:cut])
            del self.buffer[:cut]
            self._write_chunk(chunk, stop)
            if stop.is_set():
                return

    def close(self):
        w = _WINMM
        h = self.handle
        if h is None:
            self.pending = []
            self.buffer.clear()
            self.handle = None
            return
        if w is not None:
            try:
                w.waveOutReset(h)
            except Exception:
                pass
            self._reap()
            for hdr, buf, end in self.pending:
                try:
                    w.waveOutUnprepareHeader(h, ctypes.byref(hdr), ctypes.sizeof(hdr))
                except Exception:
                    pass
            self.pending = []
            try:
                w.waveOutClose(h)
            except Exception:
                pass
        self.handle = None
        self.buffer.clear()


class _AsioStream:
    """Stream stereo 16-bit PCM to an ASIO driver through the bundled asio_out helper."""

    def __init__(self, device):
        self.device = device or ""
        self.proc = None
        self.error = None
        self.chunks = 0
        self.rate = 0
        self.nch = 0
        self.last_write = 0.0
        self._latency_ms = 0.0
        self._ready = None
        self._line_thread = None
        self._closed = False

    def _start(self, rate):
        self.close()
        self.error = None
        self.chunks = 0
        self.rate = 0
        self.nch = 0
        self._latency_ms = 0.0
        self._closed = False
        clsid = resolve_asio_device(self.device)
        if not clsid:
            self.error = "ASIO driver not found: %s" % self.device
            return False
        exe = asio_helper_path()
        if not exe:
            self.error = "ASIO helper (asio_out.exe) is missing"
            return False
        try:
            p = subprocess.Popen([exe, clsid, "%d" % int(rate)], stdin=subprocess.PIPE,
                                 stdout=subprocess.DEVNULL, stderr=subprocess.PIPE,
                                 creationflags=_no_window())
        except Exception as e:
            self.error = "ASIO helper failed to start: %s" % e
            return False
        self.proc = p
        ready = threading.Event()
        self._ready = ready
        self._line_thread = threading.Thread(target=self._read_lines, args=(p, ready), daemon=True)
        self._line_thread.start()
        if not ready.wait(5.0):
            if p.poll() is None:
                self.error = "ASIO driver did not start"
                try:
                    p.kill()
                except Exception:
                    pass
            elif not self.error:
                self.error = "ASIO helper exited (%s)" % p.returncode
            self.close()
            return False
        if self.error:
            self.close()
            return False
        self.rate = int(rate)
        self.nch = 2
        return True

    def _read_lines(self, p, ready):
        try:
            for raw in iter(p.stderr.readline, b""):
                line = raw.decode("utf-8", "replace").strip()
                if not line:
                    continue
                if line.startswith("READY"):
                    fields = {}
                    for part in line.split()[1:]:
                        if "=" in part:
                            k, v = part.split("=", 1)
                            fields[k] = v
                    try:
                        buf = float(fields.get("buffer", "0"))
                        r = float(fields.get("rate", "0"))
                        if buf > 0 and r > 0:
                            self._latency_ms = buf * 1000.0 / r
                    except Exception:
                        pass
                    ready.set()
                elif line.startswith("ERROR"):
                    self.error = line[5:].strip() or "ASIO device error"
                    ready.set()
        except Exception:
            pass
        finally:
            try:
                p.stderr.close()
            except Exception:
                pass
            if ready is not None and not ready.is_set():
                if not self.error:
                    code = p.poll()
                    self.error = "ASIO helper exited%s" % ((" (%s)" % code) if code is not None else "")
                ready.set()
            elif not self._closed and self.error is None:
                code = p.poll()
                if code is not None:
                    self.error = "ASIO helper exited (%s)" % code

    def _reap(self):
        if self.proc is not None and self.proc.poll() is not None and not self._closed and self.error is None:
            self.error = "ASIO helper exited (%s)" % self.proc.returncode

    def queued_ms(self):
        return max(0.0, float(self._latency_ms))

    def feed_record(self, rec, stop):
        if len(rec) < 16 or rec[:2] != b"LA":
            return
        nch = rec[2]
        frames = struct.unpack_from("<H", rec, 4)[0]
        rate = struct.unpack_from("<I", rec, 8)[0]
        size = nch * frames * 2
        if nch < 1 or rate < 8000 or size <= 0 or len(rec) < 16 + size:
            return
        payload = rec[16:16 + size]
        if nch == 1:
            try:
                arr = struct.unpack("<%dh" % frames, payload)
                out = []
                for s in arr:
                    out.append(s)
                    out.append(s)
                payload = struct.pack("<%dh" % (frames * 2), *out)
            except Exception:
                return
        elif nch > 2:
            try:
                arr = struct.unpack("<%dh" % (nch * frames), payload)
                out = []
                for i in range(0, len(arr), nch):
                    out.append(arr[i])
                    out.append(arr[i + 1])
                payload = struct.pack("<%dh" % len(out), *out)
            except Exception:
                return
        if self.error:
            return
        if self.proc is None or self.proc.poll() is not None:
            if self.proc is not None:
                self.error = "ASIO helper exited (%s)" % self.proc.returncode
                return
            if not self._start(rate):
                return
        elif self.rate != int(rate):
            if not self._start(rate):
                return
        if self.error or self.proc is None:
            return
        try:
            self.proc.stdin.write(payload)
            self.proc.stdin.flush()
            self.chunks += 1
            self.last_write = time.monotonic()
        except Exception as e:
            self.error = self.error or ("ASIO write failed: %s" % e)

    def close(self):
        self._closed = True
        p = self.proc
        self.proc = None
        if p is not None:
            try:
                if p.stdin:
                    p.stdin.close()
            except Exception:
                pass
            try:
                p.wait(timeout=1.0)
            except Exception:
                try:
                    p.terminate()
                except Exception:
                    pass
                try:
                    p.wait(timeout=1.0)
                except Exception:
                    try:
                        p.kill()
                    except Exception:
                        pass
            t = self._line_thread
            if t is not None and t is not threading.current_thread():
                try:
                    t.join(timeout=1.0)
                except Exception:
                    pass
            try:
                if p.stderr:
                    p.stderr.close()
            except Exception:
                pass


class DesktopAudioPlayer:
    """Play the Link Audio receiver stream directly through a Windows output."""

    MAX_BACKLOG_MS = 60.0
    KEEP_BACKLOG_MS = 15.0

    def __init__(self, receiver, device=""):
        self.receiver = receiver
        self._device = device or ""
        self._lock = threading.Lock()
        self._enabled = False
        self._trimmed = 0
        self._q = None
        self._stop = None
        self._thread = None
        self._rate = 0
        self._nch = 0
        self._last_audio = 0.0
        self._last_error = None
        self._latency_ms = 0.0

    def enable(self):
        with self._lock:
            if self._enabled:
                return
            self._enabled = True
            stop = threading.Event()
            q = self.receiver.subscribe()
            self._q, self._stop = q, stop
            t = threading.Thread(target=self._run, args=(q, stop, self._device), daemon=True)
            self._thread = t
        t.start()

    def disable(self, wait=False):
        with self._lock:
            self._enabled = False
            stop, q, t = self._stop, self._q, self._thread
            self._stop = self._q = self._thread = None
        if stop is not None:
            stop.set()
        if q is not None:
            self.receiver.unsubscribe(q)
            try:
                q.put_nowait(None)
            except Exception:
                pass
        if wait and t is not None and t is not threading.current_thread():
            t.join(timeout=2.0)

    def set_enabled(self, enabled):
        if enabled:
            self.enable()
        else:
            self.disable(wait=False)

    def set_device(self, device):
        device = device or ""
        with self._lock:
            if device == self._device:
                return
            self._device = device
            was_enabled = self._enabled
        if was_enabled:
            self.disable(wait=False)
            self.enable()

    def close(self):
        self.disable(wait=True)

    def latency_ms(self):
        """Estimated output latency: buffer + waveOut device/audio-engine latency."""
        return max(0.0, float(self._latency_ms)) + 20.0

    def status(self):
        with self._lock:
            enabled = self._enabled
            t = self._thread
            running = bool(t is not None and t.is_alive())
        playing = bool(enabled and (time.monotonic() - self._last_audio) < 1.0)
        with self._lock:
            q = self._q
        try:
            qsize = q.qsize() if q is not None else 0
        except Exception:
            qsize = 0
        return {"enabled": enabled, "running": running, "playing": playing,
                "rate": self._rate, "nch": self._nch, "error": self._last_error,
                "last_audio": self._last_audio, "latency_ms": round(self.latency_ms(), 1),
                "device": self._device, "queue": qsize, "trimmed": self._trimmed}

    def _trim_backlog(self, q, rec_ms):
        """Drop stale queued records if a burst/reconnect built up audible delay."""
        if rec_ms <= 0:
            return
        try:
            qs = q.qsize()
        except Exception:
            return
        if qs * rec_ms <= self.MAX_BACKLOG_MS:
            return
        keep = max(1, int(self.KEEP_BACKLOG_MS / rec_ms))
        dropped = 0
        while qs > keep:
            try:
                q.get_nowait()
                dropped += 1
                qs -= 1
            except Exception:
                break
        if dropped:
            self._trimmed += 1

    def _run(self, q, stop, device=""):
        device = device or ""
        if device.startswith("asio:"):
            stream = _AsioStream(device[5:])
        else:
            stream = _WinWaveStream(device)
        self._last_error = None
        try:
            while not stop.is_set():
                try:
                    rec = q.get(timeout=0.25)
                except queue.Empty:
                    stream._reap()
                    self._latency_ms = stream.queued_ms()
                    if stream.error:
                        self._last_error = stream.error
                    continue
                if rec is None or stop.is_set():
                    break
                if len(rec) >= 16 and rec[:2] == b"LA":
                    frames = struct.unpack_from("<H", rec, 4)[0]
                    rate = struct.unpack_from("<I", rec, 8)[0]
                    if rate > 0:
                        self._trim_backlog(q, frames * 1000.0 / rate)
                before = stream.chunks
                stream.feed_record(rec, stop)
                if stream.error:
                    self._last_error = stream.error
                if stream.chunks != before:
                    self._last_audio = time.monotonic()
                if stream.rate:
                    self._rate = stream.rate
                if stream.nch:
                    self._nch = stream.nch
                stream._reap()
                self._latency_ms = stream.queued_ms()
        finally:
            stream.close()
            with self._lock:
                if self._thread is threading.current_thread():
                    self._thread = None


def make_obs_server(app, port=OBS_PORT):
    """Local HTTP server for OBS Browser Source.

    /obs                 full virtual controller window (buttons/LEDs + click trail when enabled)
    /obs?view=screen     clean 1280x800 MPC screen only (previous behaviour)
    /stream              matching MJPEG stream
    """
    class Handler(http.server.BaseHTTPRequestHandler):
        def log_message(self, *args):
            pass

        def do_GET(self):
            u = urllib.parse.urlparse(self.path)
            path = u.path
            qs = urllib.parse.parse_qs(u.query)
            view = "screen" if qs.get("view", [""])[0] == "screen" else "controller"
            if path in ("/", "/obs", "/obs/"):
                stream_url = "/stream?view=screen" if view == "screen" else "/stream"
                body = ("<!doctype html><html><head><meta charset='utf-8'>"
                        "<title>MPC Virtual Controller - OBS</title>"
                        "<style>html,body{margin:0;background:#000;width:100%;height:100%;overflow:hidden}"
                        "img{display:block;width:100vw;height:100vh;object-fit:contain}</style>"
                        "</head><body><img src='{STREAM}' alt='MPC Virtual Controller'>"
                        "<script src='/linkaudio.js'></script>"
                        "<script>(function(){var a=null;function start(){if(a)return;a=new MPCAudio({volume:1});a.start();}"
                        "window.addEventListener('load',function(){try{start();}catch(e){}setTimeout(start,600);});"
                        "window.addEventListener('pointerdown',function(){try{start();}catch(e){}});"
                        "})();</script></body></html>"
                        ).replace("{STREAM}", stream_url).encode("utf-8")
                self.send_response(200)
                self.send_header("Content-Type", "text/html; charset=utf-8")
                self.send_header("Content-Length", str(len(body)))
                self.send_header("Cache-Control", "no-store")
                self.end_headers()
                self.wfile.write(body)
                return
            if path == "/linkaudio.js":
                try:
                    with open(_res("linkaudio.js"), "rb") as _f:
                        body = _f.read()
                except Exception:
                    self.send_error(404)
                    return
                self.send_response(200)
                self.send_header("Content-Type", "application/javascript; charset=utf-8")
                self.send_header("Content-Length", str(len(body)))
                self.send_header("Cache-Control", "no-store")
                self.end_headers()
                self.wfile.write(body)
                return
            if path == "/audio/stream":
                audio = getattr(app, "audio", None)
                if audio is None:
                    self.send_error(503)
                    return
                q = audio.subscribe()
                self.send_response(200)
                self.send_header("Content-Type", "application/octet-stream")
                self.send_header("Cache-Control", "no-store")
                self.send_header("Connection", "close")
                self.end_headers()
                try:
                    while not app._closing:
                        try:
                            rec = q.get(timeout=1.0)
                        except queue.Empty:
                            continue
                        self.wfile.write(rec)
                        self.wfile.flush()
                except (BrokenPipeError, ConnectionResetError, OSError):
                    pass
                finally:
                    audio.unsubscribe(q)
                return
            if path == "/stream":
                self.send_response(200)
                self.send_header("Content-Type", "multipart/x-mixed-replace; boundary=mpcframe")
                self.send_header("Cache-Control", "no-store")
                self.send_header("Connection", "close")
                self.end_headers()
                try:
                    self.wfile.write(b"--mpcframe\r\n")
                    self.wfile.flush()
                    if view == "controller":
                        while not app._closing:
                            t0 = time.monotonic()
                            data = app._obs_controller_jpeg()
                            if data:
                                part = ("Content-Type: image/jpeg\r\nContent-Length: %d\r\n\r\n" %
                                        len(data)).encode("ascii")
                                self.wfile.write(part + data + b"\r\n--mpcframe\r\n")
                                self.wfile.flush()
                            delay = 0.16 - (time.monotonic() - t0)
                            if delay > 0:
                                time.sleep(delay)
                        return
                    last = 0
                    last_part = None
                    resent = True
                    while not app._closing:
                        seq, png = app._obs_wait(last, 0.25)
                        if png is None:
                            continue
                        if seq == last:
                            # A browser displays an MJPEG part only once the next part arrives.
                            # If the MPC screen is static, resend the last frame once.
                            if last_part is not None and not resent:
                                self.wfile.write(last_part)
                                self.wfile.flush()
                                resent = True
                            continue
                        last = seq
                        resent = False
                        try:
                            if HAVE_PIL:
                                im = Image.open(io.BytesIO(png)).convert("RGB")
                                buf = io.BytesIO()
                                im.save(buf, "JPEG", quality=85)
                                data = buf.getvalue()
                                ctype = "image/jpeg"
                            else:
                                data = png
                                ctype = "image/png"
                        except Exception:
                            continue
                        part = ("Content-Type: %s\r\nContent-Length: %d\r\n\r\n" %
                                (ctype, len(data))).encode("ascii")
                        last_part = part + data + b"\r\n--mpcframe\r\n"
                        self.wfile.write(last_part)
                        self.wfile.flush()
                except (BrokenPipeError, ConnectionResetError, OSError):
                    pass
                return
            self.send_error(404)

    class Server(http.server.ThreadingHTTPServer):
        daemon_threads = True
        allow_reuse_address = True

    return Server(("127.0.0.1", port), Handler)


class Worker:
    """One background thread for HTTP/SSH work; results come back on the Tk thread."""

    def __init__(self, post):
        self.post = post
        self.q = queue.Queue()
        threading.Thread(target=self._run, daemon=True).start()

    def submit(self, fn, done=None):
        self.q.put((fn, done))

    def _run(self):
        while True:
            fn, done = self.q.get()
            try:
                res = fn()
                err = None
            except Exception as e:
                res, err = None, e
            if done:
                self.post(lambda res=res, err=err, done=done: done(res, err))


class DarkScrollbar(tk.Canvas):
    """Thin dark vertical scrollbar drawn on a Canvas (classic tk.Scrollbar ignores colours on Windows)."""

    def __init__(self, parent, command, width=14, bg=FIELD_BG):
        super().__init__(parent, width=width, bg=bg, highlightthickness=0, bd=0, cursor="arrow")
        self.command = command
        self._first = 0.0
        self._last = 1.0
        self._drag_offset = None
        self._hover = False
        self.bind("<Configure>", lambda e: self._draw())
        self.bind("<ButtonPress-1>", self._press)
        self.bind("<B1-Motion>", self._motion)
        self.bind("<ButtonRelease-1>", self._release)
        self.bind("<Enter>", lambda e: self._set_hover(True))
        self.bind("<Leave>", lambda e: self._set_hover(False))

    def set(self, first, last):
        try:
            self._first, self._last = float(first), float(last)
        except Exception:
            self._first, self._last = 0.0, 1.0
        self._draw()

    def _size(self):
        w, h = self.winfo_width(), self.winfo_height()
        if w <= 1:
            w = 14
        if h <= 1:
            h = 100
        return w, h

    def _thumb_box(self):
        w, h = self._size()
        span = max(0.0, self._last - self._first)
        if span >= 0.999 or h <= 2:
            return None
        th = max(24, int(round(span * h)))
        y0 = int(round(self._first * h))
        y0 = max(0, min(h - th, y0))
        return 3, y0 + 2, w - 3, y0 + th - 2

    def _draw(self):
        self.delete("all")
        w, h = self._size()
        self.create_rectangle(0, 0, w, h, fill=FIELD_BG, outline="")
        box = self._thumb_box()
        if box:
            fill = ("#5d6878" if self._hover else "#3a4350")
            if self._drag_offset is not None:
                fill = ACCENT
            x0, y0, x1, y1 = box
            r = max(1, (x1 - x0) // 2)
            pts = [x0 + r, y0, x1 - r, y0, x1, y0, x1, y0 + r, x1, y1 - r, x1, y1,
                   x1 - r, y1, x0 + r, y1, x0, y1, x0, y1 - r, x0, y0 + r, x0, y0]
            self.create_polygon(pts, smooth=True, splinesteps=12, fill=fill, outline="")

    def _set_hover(self, hover):
        self._hover = hover
        self._draw()

    def _press(self, event):
        box = self._thumb_box()
        if not box:
            return
        x0, y0, x1, y1 = box
        h = max(1, self._size()[1])
        if y0 <= event.y <= y1:
            self._drag_offset = event.y - y0
        else:
            thumb_h = y1 - y0
            self._drag_offset = thumb_h // 2
            self._drag_to(event.y)
        self._draw()

    def _motion(self, event):
        if self._drag_offset is not None:
            self._drag_to(event.y)

    def _release(self, _event):
        self._drag_offset = None
        self._draw()

    def _drag_to(self, y):
        h = max(1, self._size()[1])
        box = self._thumb_box()
        if not box:
            return
        thumb_h = box[3] - box[1]
        top = max(0, min(h - thumb_h, y - self._drag_offset))
        span = max(0.0001, self._last - self._first)
        max_first = max(0.0, 1.0 - span)
        frac = 0.0 if (h - thumb_h) <= 0 else (top / float(h - thumb_h)) * max_first
        try:
            self.command("moveto", frac)
        except Exception:
            pass


class ScrollFrame(tk.Frame):
    def __init__(self, parent, bg=BG, **kw):
        super().__init__(parent, bg=bg, **kw)
        self.canvas = tk.Canvas(self, bg=bg, highlightthickness=0, bd=0)
        self.vs = DarkScrollbar(self, command=self.canvas.yview, width=14,
                                bg=(FIELD_BG if bg == CARD_BG else BG))
        self.inner = tk.Frame(self.canvas, bg=bg)
        self._win = self.canvas.create_window((0, 0), window=self.inner, anchor="nw")
        self.canvas.configure(yscrollcommand=self.vs.set)
        self.canvas.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        self.vs.pack(side=tk.RIGHT, fill=tk.Y, padx=(2, 0))
        self.inner.bind("<Configure>", lambda e: self.canvas.configure(scrollregion=self.canvas.bbox("all")))
        self.canvas.bind("<Configure>", lambda e: self.canvas.itemconfigure(self._win, width=e.width))


# ---------------------------------------------------------------------------
# Pillow panel renderer helpers (coordinates in actual rendered pixels)
# ---------------------------------------------------------------------------
_FONT_CACHE = {}


class RoundButton(tk.Canvas):
    """Rounded canvas button with hover/press states, used by the toolbar and dialogs."""

    def __init__(self, parent, text, command=None, accent=False, primary=False,
                 bg=TOOLBAR_BG, height=26, width=None, pad=22, min_width=34,
                 radius=7, font_size=9, bold=False, wrap=None):
        self.command = command
        self.text = text
        self.accent = accent
        self.primary = primary
        self._hover = False
        self._pressed = False
        self._enabled = True
        self._latched = False
        self._wrap = wrap
        self._pad = pad
        self._min_width = min_width
        self._radius = radius
        self._fixed_width = width is not None
        self._font = tkfont.Font(family="Segoe UI", size=font_size, weight=("bold" if bold else "normal"))
        if width is None:
            width = max(min_width, self._font.measure(text) + pad)
        super().__init__(parent, width=width, height=height, bg=bg,
                         highlightthickness=0, bd=0, cursor="hand2", takefocus=0)
        self._draw()
        self.bind("<Enter>", self._on_enter)
        self.bind("<Leave>", self._on_leave)
        self.bind("<ButtonPress-1>", self._on_press)
        self.bind("<ButtonRelease-1>", self._on_release)

    def _palette(self):
        if not self._enabled:
            return "#15181d", "#252a32", "#59616d"
        if self._pressed:
            return ("#b85e00" if self.primary else "#e07a00"), "#ffcf89", ("#fff7ec" if self.primary else "#1b1206")
        if self.primary:
            if self._hover:
                return "#f08412", "#ffc36b", "#ffffff"
            return "#d86e00", "#e78a22", "#fff7ec"
        if self.accent or self._latched:
            if self._hover:
                return "#3a2a14", "#ffb347", "#ffe2b3"
            return "#2a1f11", "#9a6522", "#ffc66d"
        if self._hover:
            return "#2b3038", "#5d6675", "#ffffff"
        return BTN_BG, BTN_EDGE, BTN_FG

    def _draw(self):
        self.delete("all")
        fill, outline, fg = self._palette()
        w, h = int(self["width"]), int(self["height"])
        r = min(self._radius, max(1, w // 2 - 1), max(1, h // 2 - 1))
        x0, y0, x1, y1 = 1, 1, w - 1, h - 1
        pts = [x0 + r, y0, x1 - r, y0, x1, y0, x1, y0 + r, x1, y1 - r, x1, y1,
               x1 - r, y1, x0 + r, y1, x0, y1, x0, y1 - r, x0, y0 + r, x0, y0]
        self.create_polygon(pts, smooth=True, splinesteps=24, fill=fill,
                            outline=outline, width=1)
        opts = {"text": self.text, "font": self._font, "fill": fg}
        if self._wrap:
            opts["width"] = max(10, w - 16)
            opts["justify"] = "center"
        self.create_text(w / 2.0, h / 2.0, **opts)

    def _on_enter(self, _event=None):
        if not self._enabled:
            return
        self._hover = True
        self._draw()

    def _on_leave(self, _event=None):
        self._hover = False
        self._pressed = False
        self._draw()

    def _on_press(self, _event=None):
        if not self._enabled:
            return
        self._pressed = True
        self._draw()

    def _on_release(self, event=None):
        was_pressed = self._pressed
        self._pressed = False
        self._draw()
        if not self._enabled:
            return
        if was_pressed and event is not None and 0 <= event.x <= int(self["width"]) and 0 <= event.y <= int(self["height"]):
            if self.command is not None:
                try:
                    self.command()
                except Exception:
                    pass

    def set_text(self, text):
        self.text = text
        if not self._fixed_width:
            self.configure(width=max(self._min_width, self._font.measure(text) + self._pad))
        self._draw()

    def set_enabled(self, enabled):
        self._enabled = bool(enabled)
        self._pressed = False
        self.configure(cursor=("hand2" if enabled else "arrow"))
        self._draw()

    def set_latched(self, latched):
        self._latched = bool(latched)
        self._draw()


ToolbarButton = RoundButton


class RoundCheck(tk.Canvas):
    """Checkbox drawn on a Canvas, matching the rounded dialog style."""

    def __init__(self, parent, text, variable, command=None, bg=CARD_BG, font_size=9):
        self.variable = variable
        self.command = command
        self._bg = bg
        self._hover = False
        self._font = tkfont.Font(family="Segoe UI", size=font_size)
        w = self._font.measure(text) + 30
        super().__init__(parent, width=w, height=24, bg=bg, highlightthickness=0,
                         bd=0, cursor="hand2", takefocus=0)
        self._text = text
        self._draw()
        self.bind("<ButtonPress-1>", self._toggle)
        self.bind("<Enter>", lambda e: self._set_hover(True))
        self.bind("<Leave>", lambda e: self._set_hover(False))

    def _set_hover(self, hover):
        self._hover = hover
        self._draw()

    def _toggle(self, _event=None):
        self.variable.set(not bool(self.variable.get()))
        self._draw()
        if self.command is not None:
            try:
                self.command()
            except Exception:
                pass

    def _draw(self):
        self.delete("all")
        on = bool(self.variable.get())
        w, h = int(self["width"]), int(self["height"])
        y = (h - 16) / 2.0
        box_fill = ACCENT if on else FIELD_BG
        box_edge = "#ffb347" if (on and self._hover) else (ACCENT if on else ("#5d6675" if self._hover else "#4a5260"))
        self.create_rectangle(1, y, 17, y + 16, fill=box_fill, outline=box_edge, width=1)
        if on:
            self.create_line(4, y + 8, 7.5, y + 12, 14, y + 4, fill="#ffffff", width=2,
                             capstyle=tk.ROUND, joinstyle=tk.ROUND)
        self.create_text(24, h / 2.0, text=self._text, anchor="w", font=self._font,
                         fill=("#ffffff" if (self._hover or on) else BTN_FG))


def _ui_entry(parent, textvariable, width=28, font=("Segoe UI", 10)):
    return tk.Entry(parent, textvariable=textvariable, width=width, font=font,
                    bg=FIELD_BG, fg=FG, insertbackground=ACCENT, relief=tk.FLAT,
                    highlightthickness=1, highlightbackground=FIELD_EDGE,
                    highlightcolor=ACCENT, bd=0)


def _ui_card(parent, title=None, pack_kw=None):
    """Bordered section card; returns (outer frame, inner body frame)."""
    outer = tk.Frame(parent, bg=CARD_BG, highlightbackground=CARD_EDGE,
                     highlightthickness=1, bd=0)
    if pack_kw:
        outer.pack(**pack_kw)
    inner = tk.Frame(outer, bg=CARD_BG)
    if title:
        head = tk.Frame(outer, bg=CARD_BG)
        head.pack(fill=tk.X, padx=14, pady=(10, 0))
        tk.Frame(head, bg=ACCENT, width=3, height=11).pack(side=tk.LEFT, padx=(0, 7))
        tk.Label(head, text=title.upper(), bg=CARD_BG, fg=ACCENT,
                 font=("Segoe UI", 8, "bold")).pack(side=tk.LEFT)
        inner.pack(fill=tk.BOTH, expand=True, padx=14, pady=(7, 12))
    else:
        inner.pack(fill=tk.BOTH, expand=True, padx=14, pady=12)
    return outer, inner


def _panel_font(size, bold=True):
    if not HAVE_PIL:
        return None
    key = (size, bold)
    if key in _FONT_CACHE:
        return _FONT_CACHE[key]
    candidates = []
    if bold:
        candidates += ["C:/Windows/Fonts/segoeuib.ttf", "C:/Windows/Fonts/seguisb.ttf", "C:/Windows/Fonts/arialbd.ttf"]
    else:
        candidates += ["C:/Windows/Fonts/segoeui.ttf", "C:/Windows/Fonts/arial.ttf"]
    # the same fonts seen from WSL, then common Linux fonts (offline renders, Linux runs)
    candidates += [c.replace("C:/", "/mnt/c/") for c in candidates]
    candidates += ["/usr/share/fonts/truetype/dejavu/DejaVuSans%s.ttf" % ("-Bold" if bold else ""),
                   "DejaVuSans%s.ttf" % ("-Bold" if bold else "")]
    font = None
    for path in candidates:
        if os.path.exists(path):
            try:
                font = ImageFont.truetype(path, int(round(size)))
                break
            except Exception:
                pass
    if font is None:
        try:
            font = ImageFont.load_default()
        except Exception:
            font = None
    _FONT_CACHE[key] = font
    return font


def _draw_round_gradient(img, box, radius, top, bottom, outline, outline_w, shadow=True):
    """Draw a rounded vertical-gradient rectangle onto an RGBA image (local tile, fast)."""
    x0, y0, x1, y1 = (int(round(v)) for v in box)
    w, h = x1 - x0, y1 - y0
    if w <= 1 or h <= 1:
        return
    radius = max(1, min(int(round(radius)), w // 2, h // 2))
    d = ImageDraw.Draw(img)
    if shadow:
        off = max(2, int(round(h * 0.055)))
        sc = tuple(shadow) if isinstance(shadow, (tuple, list)) else (74, 11, 15)   # True = the red panel's shadow
        d.rounded_rectangle((x0, y0 + off, x1, y1 + off), radius=radius, fill=sc + (255,))
    tile = Image.new("RGBA", (w, h), (0, 0, 0, 0))
    td = ImageDraw.Draw(tile)
    for yy in range(h):
        t = yy / max(1, h - 1)
        col = tuple(int(round(top[i] * (1 - t) + bottom[i] * t)) for i in range(3)) + (255,)
        td.line((0, yy, w, yy), fill=col)
    mask = Image.new("L", (w, h), 0)
    ImageDraw.Draw(mask).rounded_rectangle((0, 0, w - 1, h - 1), radius=radius, fill=255)
    tile.putalpha(mask)
    img.alpha_composite(tile, (x0, y0))
    if outline is not None:
        d.rounded_rectangle((x0, y0, x1 - 1, y1 - 1), radius=radius, outline=outline + (255,),
                            width=max(1, int(round(outline_w))))


def _ellipse(d, cx, cy, r, fill=None, outline=None, width=1):
    d.ellipse((cx - r, cy - r, cx + r, cy + r), fill=fill, outline=outline, width=max(1, int(round(width))))


_PAD_TILE_CACHE = {}


PAD_PEAK_FLOOR = 18.0
_PAD_PEAK = PAD_PEAK_FLOOR


def pad_reset_peak():
    global _PAD_PEAK
    _PAD_PEAK = PAD_PEAK_FLOOR


def pad_note_peak(rgb):
    """Track the brightest pad channel seen so dim/bright note pulses keep their ratio."""
    global _PAD_PEAK
    try:
        m = max(float(c) for c in rgb)
    except Exception:
        return False
    if m > _PAD_PEAK:
        _PAD_PEAK = m
        return True
    return False


def pad_rgb_bright(rgb, peak=None):
    """Map an MPC pad LED colour to display RGB while preserving its brightness level.

    The MPC sends raw 0..127 colours scaled by its LED-brightness setting; the app stores
    them 0..255. Normalising every state to full brightness hid note flashes (dim yellow
    4,4,0 and bright yellow 9,9,0 looked identical). Scale relative to the brightest
    channel seen (at least PAD_PEAK_FLOOR), so active/flash states stay bright and dim
    rests become visibly dimmer while keeping the hue."""
    r, g, b = (max(0, min(255, int(c))) for c in rgb)
    m = max(r, g, b)
    if m <= 0:
        return (0, 0, 0)
    ref = max(float(peak if peak is not None else _PAD_PEAK), float(m), 1.0)
    scale = 255.0 / ref
    return (min(255, int(round(r * scale))),
            min(255, int(round(g * scale))),
            min(255, int(round(b * scale))))


def pad_tile_photo(rgb, w_px, h_px):
    """Render one pad tile (rounded coloured LED outline + dark cap) at the requested display size."""
    if not HAVE_PIL:
        return None
    col = pad_rgb_bright(rgb)
    key = (col, int(w_px), int(h_px))
    if key in _PAD_TILE_CACHE:
        return _PAD_TILE_CACHE[key]
    S = 3
    W, H = max(9, int(round(w_px)) * S), max(9, int(round(h_px)) * S)
    img = Image.new("RGBA", (W, H), (0, 0, 0, 0))
    m = min(W, H)
    margin = max(1, int(round(0.03 * m)))
    radius = max(2, int(round(0.14 * m)))
    outer = (margin, margin, W - margin, H - margin)
    _draw_round_gradient(img, outer, radius, col, tuple(int(c * 0.55) for c in col),
                         (15, 15, 15), max(1, int(round(0.018 * m))), shadow=False)
    inset = margin + max(2, int(round(0.055 * m)))
    inner = (inset, inset, W - inset, H - inset)
    inner_r = max(2, int(round(0.09 * m)))
    _draw_round_gradient(img, inner, inner_r, (44, 44, 44), (18, 18, 18),
                         (10, 10, 10), max(1, int(round(0.012 * m))), shadow=False)
    ImageDraw.Draw(img).rounded_rectangle(inner, radius=inner_r,
                                          outline=tuple(int(c * 0.62) for c in col) + (255,),
                                          width=max(1, int(round(0.014 * m))))
    out = img.resize((max(1, int(w_px)), max(1, int(h_px))), _LANCZOS)
    photo = ImageTk.PhotoImage(out)
    if len(_PAD_TILE_CACHE) > 300:
        _PAD_TILE_CACHE.clear()
    _PAD_TILE_CACHE[key] = photo
    return photo


def led7(rgb):
    """A 7-bit colour from the surface sysex as 8-bit; a gamma lifts the low values (the Force shows empty
    clip slots at a few percent of the track colour) without turning dim colours into full ones."""
    if not any(rgb):
        return None
    # LEDs look much brighter than their PWM value: MPC's "white" is only 25/127 but reads as white on the pads
    return tuple(min(255, int(round(255.0 * 1.35 * (max(0, int(c)) / 127.0) ** 0.4))) for c in rgb)


_ZONE_CACHE = {}


def pad_zone_image(zones, num, w_px, h_px):
    """A Live III / Force pad: grey cap, pad number, and its LEDs (1 = whole edge, 4 = the four corners)."""
    key = (tuple(zones), num, int(w_px), int(h_px))
    if key in _ZONE_CACHE:
        return _ZONE_CACHE[key]
    if len(_ZONE_CACHE) > 400:              # colours change all the time: keep the cache bounded (both pad styles)
        _ZONE_CACHE.clear()
    S = 3
    W, H = max(9, int(round(w_px)) * S), max(9, int(round(h_px)) * S)
    img = Image.new("RGBA", (W, H), (0, 0, 0, 0))
    d = ImageDraw.Draw(img)
    m = min(W, H)
    rad = max(2, int(0.05 * m))
    d.rounded_rectangle((0, 0, W - 1, H - 1), radius=rad, fill=(20, 20, 22, 255))
    ring = max(2, int(0.075 * m))
    inset = max(1, int(0.03 * m))
    off = (58, 58, 62)
    if len(zones) == 4:
        # corners: 0 bottom-left, 1 bottom-right, 2 top-right, 3 top-left is a guess to check on the device
        aw, ah = int(W * 0.40), int(H * 0.40)
        x0, y0, x1, y1 = inset, inset, W - 1 - inset, H - 1 - inset
        boxes = {   # each corner = a horizontal and a vertical arm
            3: [(x0, y0, x0 + aw, y0 + ring), (x0, y0, x0 + ring, y0 + ah)],
            2: [(x1 - aw, y0, x1, y0 + ring), (x1 - ring, y0, x1, y0 + ah)],
            1: [(x1 - aw, y1 - ring, x1, y1), (x1 - ring, y1 - ah, x1, y1)],
            0: [(x0, y1 - ring, x0 + aw, y1), (x0, y1 - ah, x0 + ring, y1)],
        }
        for z, rects in boxes.items():
            col = zones[z] or off
            for r in rects:
                d.rectangle(r, fill=col + (255,))
    else:
        # Force: the whole pad lights up; unlit pads are the grey cap
        col = zones[0]
        fill = col if col else (62, 62, 66)
        d.rounded_rectangle((inset, inset, W - 1 - inset, H - 1 - inset), radius=rad, fill=fill + (255,))
        d.rounded_rectangle((inset, inset, W - 1 - inset, H - 1 - inset), radius=rad, outline=(10, 10, 10, 255),
                            width=max(1, int(0.02 * m)))
        out = img.resize((max(1, int(w_px)), max(1, int(h_px))), _LANCZOS)
        _ZONE_CACHE[key] = out
        return out
    cap = inset + ring + max(1, int(0.02 * m))
    d.rounded_rectangle((cap, cap, W - 1 - cap, H - 1 - cap), radius=max(1, rad // 2), fill=(74, 74, 78, 255))
    if num is not None:
        f = _panel_font(max(6, int(0.10 * m)), True)
        d.text((cap + int(0.05 * m), cap + int(0.03 * m)), "%02d" % num, font=f, fill=(200, 200, 200, 255))
    out = img.resize((max(1, int(w_px)), max(1, int(h_px))), _LANCZOS)
    _ZONE_CACHE[key] = out
    return out


def lit_overlay_image(rgb, alpha, w_px, h_px, radius_px):
    img = Image.new("RGBA", (max(1, int(w_px)), max(1, int(h_px))), (0, 0, 0, 0))
    ImageDraw.Draw(img).rounded_rectangle((0, 0, img.width - 1, img.height - 1), radius=max(1, int(radius_px)),
                                          fill=tuple(rgb) + (int(alpha),), outline=tuple(rgb) + (255,),
                                          width=max(1, int(round(min(w_px, h_px) * 0.06))))
    return img


_LED_TILE_CACHE = {}


def led_colour(value, name=None):
    """Map the MPC's button-LED CC value to an overlay colour; None = unlit/default cap.

    Per the MPC SDK controller-mode-midi docs (buttons-and-leds.md), MPC One+ button LEDs are
    single/two-colour with a dim state:
        0x00 off, 0x01 first colour dim, 0x02 second colour dim,
        0x03 first colour full, 0x04 second colour full.
    On the MPC One+ the first colour is white and the second is red (16 LEVELS turns red while
    the Notes page is open = value 4; SHIFT-held UNDO/REDO is dim red = value 2)."""
    v = int(value)
    # Value 2 = second colour dim, 4 = second colour full. On the MPC One+ the pad-bank
    # buttons (A/B/C/D - i.e. their E/F/G/H Shift labels) are red LEDs: all four glow dim red
    # and the selected bank is bright red.
    return {
        2: (156, 42, 38),          # second colour dim: dim red (REDO during Shift, unselected banks)
        3: (255, 252, 242),        # first colour full: bright white (with glow)
        4: (255, 72, 58),          # second colour full: red (16 LEVELS in Notes, TC, selected bank)
    }.get(v)


def button_led_photo(rgb, w_px, h_px, radius_px):
    """Lit button cap: a full-size glossy rounded tile with a soft glow halo behind it."""
    if not HAVE_PIL:
        return None
    glow_px = max(2, int(round(min(w_px, h_px) * 0.16)))
    key = (tuple(rgb), int(w_px), int(h_px), int(round(radius_px)), glow_px)
    if key in _LED_TILE_CACHE:
        return _LED_TILE_CACHE[key]
    S = 3
    cw, ch = max(9, int(round(w_px)) * S), max(9, int(round(h_px)) * S)
    pad = glow_px * S
    W, H = cw + 2 * pad, ch + 2 * pad
    img = Image.new("RGBA", (W, H), (0, 0, 0, 0))
    r = max(2, min(int(round(radius_px * S)), cw // 2, ch // 2))

    # soft glow halo behind the cap
    gl = Image.new("RGBA", (W, H), (0, 0, 0, 0))
    gd = ImageDraw.Draw(gl)
    for i in range(pad, 0, -1):
        a = int(10 + 55 * (1.0 - i / float(pad)) ** 2)
        gd.rounded_rectangle((pad - i, pad - i, pad + cw + i - 1, pad + ch + i - 1),
                             radius=r + i, fill=tuple(rgb) + (a,))
    img.alpha_composite(gl)

    def mix(c, f, add=0):
        return tuple(max(0, min(255, int(round(c * f + add)))) for c in rgb)

    # glossy 3-stop vertical gradient (bright top, saturated middle, slightly darker bottom)
    tile = Image.new("RGBA", (cw, ch), (0, 0, 0, 0))
    td = ImageDraw.Draw(tile)
    top, mid, bot = mix(rgb, 0.80, 48), rgb, mix(rgb, 0.78, 0)
    for yy in range(ch):
        t = yy / max(1, ch - 1)
        if t < 0.45:
            k = t / 0.45
            col = tuple(int(round(top[i] * (1 - k) + mid[i] * k)) for i in range(3))
        else:
            k = (t - 0.45) / 0.55
            col = tuple(int(round(mid[i] * (1 - k) + bot[i] * k)) for i in range(3))
        td.line((0, yy, cw, yy), fill=col + (255,))
    mask = Image.new("L", (cw, ch), 0)
    ImageDraw.Draw(mask).rounded_rectangle((0, 0, cw - 1, ch - 1), radius=r, fill=255)
    tile.putalpha(mask)
    img.alpha_composite(tile, (pad, pad))
    d = ImageDraw.Draw(img)
    d.rounded_rectangle((pad, pad, pad + cw - 1, pad + ch - 1), radius=r,
                        outline=mix(rgb, 0.55, 0) + (255,),
                        width=max(1, int(round(0.02 * min(cw, ch)))))
    inset = max(2, int(round(0.10 * min(cw, ch))))
    if cw - 2 * inset > 4 and ch - 2 * inset > 4:
        hl = mix(rgb, 0.9, 30) + (170,)
        d.rounded_rectangle((pad + inset, pad + inset,
                             pad + cw - 1 - inset, pad + max(inset + 2, int(ch * 0.62))),
                            radius=max(2, r - inset), outline=hl,
                            width=max(1, int(round(0.018 * min(cw, ch)))))
    out = img.resize((cw // S + 2 * glow_px, ch // S + 2 * glow_px), _LANCZOS)
    photo = ImageTk.PhotoImage(out)
    if len(_LED_TILE_CACHE) > 300:
        _LED_TILE_CACHE.clear()
    _LED_TILE_CACHE[key] = photo
    return photo


# ---------------------------------------------------------------------------
class App:
    model = "one"            # class defaults, so partly built instances (tests, tools) act as the MPC One
    device_layout = None
    profile_path = None

    def __init__(self, root, conn, info, buttons, knobs, meta, model="one",
                 screen_source="addin", rscreen_password=""):
        self.screen_source = screen_source if rscreen is not None else "addin"
        self.rscreen_password = rscreen_password
        self.rs = None
        self.recorder = None
        self.root = root
        self.model = model if model in MODELS else "one"
        self.profile_path = PROFILE_PATH if getattr(self, "model", "one") == "one" else os.path.join(DEVICES_DIR, self.model, "buttons.conf")
        self.knob_names = dict(KNOB_NAMES)     # knob index -> turn name; device models replace these
        self.touch_names = dict(TOUCH_NAMES)   # knob index -> touch-note button name
        self.device_layout = None
        self.conn = conn
        self.info = info
        self.meta = meta
        self.buttons = buttons
        self.knobs = knobs
        self.available = set(buttons)
        self.latched = {}            # name -> popup widget (or None for canvas controls)
        self._closing = False
        self._fullscreen = False
        self.ui_calls = queue.Queue()
        self.worker = Worker(self.post)
        self._ql_ops = collections.deque()
        self._ql_cond = threading.Condition()
        self._ql_sent_touch = set()
        self._qlink_active = set()
        self._popups = {}
        self.macros = load_macros()
        self.macro_selected = 0
        self._macro_recording = None
        self._macro_record_last_t = 0.0
        self._macro_ui_refresh = None
        self._macro_playing = False
        self._macro_play_stop = None
        self._macro_play_thread = None
        self._macro_play_text = ""
        self._diag_text = None
        self._diag_capture_btn = None
        self._diag_dur_var = None

        # screen / canvas state
        self._scale = 0.0
        self._ox = 0
        self._oy = 0
        self._panel_base_img = None
        self._panel_photo = None
        self._bg_item = None
        self._screen_item = None
        self._screen_photo = None
        self._screen_notice = None    # (title, detail, error) drawn over the virtual touch screen
        self._last_frame_pil = None
        self._last_frame_png = None
        self._resize_job = None
        self._pending_canvas_size = None
        self.big_label = None
        self.big_photo = None
        self._big_popup = None
        self._drag = None
        self._knob_drag = None
        self._dial_drag = None
        self._knob_lines = []
        self._dial_line = None
        self._led_items = []
        self._knob_ticks = []
        self._dial_ticks = []
        self._dial_marker = None
        self._btn_led_photos = []
        self.button_leds = {}        # button name -> MPC LED CC value (channel 0, CC = note)
        _cfg = load_config()
        self.skin_key = _cfg.get("skin") if _cfg.get("skin") in SKINS else "red"
        self.skin = SKINS[self.skin_key]
        # The wide ("Expand") layout: MPC One and Force; the Live III has one panel size.
        self.layout_mode = (_cfg.get("layout") if _cfg.get("layout") in ("square", "wide") else "square") \
            if _has_wide_layout(getattr(self, "model", "one")) else "square"
        self.trail_enabled = bool(_cfg.get("trail", False))
        self.trail_screen = bool(_cfg.get("trail_screen", True))
        self.trail_controls = bool(_cfg.get("trail_controls", True))
        self.trail_hardware = bool(_cfg.get("trail_hardware", True))
        self.trail_sync = bool(_cfg.get("trail_sync", True))
        self.trail_colors = {
            "screen": _trail_color(_cfg.get("trail_color_screen"), DEFAULT_TRAIL_COLORS["screen"]),
            "controls": _trail_color(_cfg.get("trail_color_controls"), DEFAULT_TRAIL_COLORS["controls"]),
            "hardware": _trail_color(_cfg.get("trail_color_hardware"), DEFAULT_TRAIL_COLORS["hardware"]),
        }
        self._trail_seq = 0
        self._trail_last = None
        self._trail_anims = []
        self._trail_tick_job = None
        self._local_action_times = {}
        self._hw_trail_last = {}
        self._hw_fast_last = {}
        self.pad_colors = {}
        self._pad_save_job = None
        self._pad_pending = {}
        self._pad_drawn_at = {}
        self._pad_pump_jobs = {}
        self._knob_angles = [0.0] * 8
        self._dial_angle = 0.0
        self._screen_touch_down = False
        self._screen_last_xy = (0, 0)
        self._screen_last_t = 0.0
        self.qlink_bank = 1
        try:
            with open(BANK_STATE_PATH, encoding="ascii") as _f:
                _b = int(_f.read().strip())
                if 1 <= _b <= 4:
                    self.qlink_bank = _b
        except Exception:
            pass
        self._led_proc = None
        self._obs_cond = threading.Condition()
        self._obs_seq = 0
        self._obs_png = None
        self._obs_server = None
        self._obs_url = None
        if self.screen_source == "akai":
            # picture, touch and audio from the MPC's own screen sharing (port 7447); the audio feeds the same
            # desktop player, output picker and OBS audio as Link Audio does
            def on_rs_status(t):
                self.post(lambda t=t: self._rs_status(t))
            self.rs = rscreen.RemoteScreen(self.conn.host, self.rscreen_password,
                                           on_frame=self._rs_frame, on_audio=self._rs_audio,
                                           on_status=on_rs_status)
            self.rs.want_audio = False
            self.audio = rscreen.RemoteScreenAudio(self.rs)
            self._route_touch_to_rscreen()
        else:
            self.audio = LinkAudioReceiver(remote_host=self.conn.host,
                                           remote_user=getattr(self.conn, "user", "root"))
        self.desktop_audio_enabled = bool(_cfg.get("audio", True))
        self.audio_device = str(_cfg.get("audio_device", "") or "")
        self.screen_fast = bool(_cfg.get("screen_fast", False))
        self._screen_gen = 0
        self._screen_resp = None
        self._screen_notice = ("Connecting to MPC screen...", "", False)
        self.audio_player = DesktopAudioPlayer(self.audio, self.audio_device)
        self._audio_badge_next = 0.0
        self._obs_capture_lock = threading.Lock()
        self._top_hwnd = None

        root.title(APP_NAME)
        try:
            root.iconbitmap(default=ICON_PATH)
        except Exception:
            pass
        root.configure(bg=BG)
        wide = getattr(self, "layout_mode", "square") == "wide"
        root.geometry(_main_window_geometry(root, wide, self._wide_aspect() if wide else None))
        root.minsize(760, 720)
        root.resizable(True, True)
        root.protocol("WM_DELETE_WINDOW", self.on_close)
        root.bind("<F11>", lambda e: self.toggle_fullscreen())
        root.bind("<Escape>", self._escape)

        self._build_model()
        self._build_led_names()
        self._load_pad_colors()
        self._load_button_leds()
        self._build_toolbar()
        self._build_canvas()
        self._build_statusbar()
        if HAVE_PIL:
            self._panel_base_img = self._render_panel_base()
        self._poll_ui()
        threading.Thread(target=self._qlink_worker, daemon=True).start()
        if self.rs is not None:
            self.rs.start()
            self.root.after(5000, self._watch_rscreen)
        else:
            threading.Thread(target=self._screen_loop, daemon=True).start()
        if getattr(self, "model", "one") == "one":      # usbmon LED/pad mirroring is MPC One specific (Live III kernels have no usbmon)
            threading.Thread(target=self._led_monitor_loop, daemon=True).start()
            threading.Thread(target=self._hardware_listen_loop, daemon=True).start()
        else:                                           # Live III / Force: the addin's /leds and /input
            threading.Thread(target=self._device_led_loop, daemon=True).start()
        if self.desktop_audio_enabled:
            self.audio_player.enable()
        self.root.after(2000, self._keepalive)
        if getattr(self, "device_layout", None):
            self.root.after(1500, self._check_profile)

    # ------------------------------------------------------------- model
    def _build_led_names(self):
        """Map the MPC's button-LED CC numbers and control-surface messages to profile names."""
        self.led_names = {}
        self.hw_msg_map = {}
        try:
            with open(getattr(self, "profile_path", None) or PROFILE_PATH, encoding="utf-8") as f:
                for line in f:
                    line = line.strip()
                    if not line or line.startswith("#") or "=" not in line:
                        continue
                    name, rhs = line.split("=", 1)
                    parts = rhs.split()
                    if len(parts) != 2:
                        continue
                    name = name.strip()
                    tok = parts[0]
                    try:
                        channel = int(parts[1])
                    except ValueError:
                        continue
                    if tok.startswith("cc"):
                        try:
                            number = int(tok[2:])
                        except ValueError:
                            continue
                        self.hw_msg_map[("cc", number, channel)] = name
                    else:
                        try:
                            note = int(tok)
                        except ValueError:
                            continue
                        self.hw_msg_map[("note", note, channel)] = name
                        if channel == 1:
                            self.led_names[note] = name
        except Exception:
            pass

    def _wide_aspect(self):
        """Width/height of a Live III / Force wide panel, or None (MPC One sizes its own window)."""
        model = getattr(self, "model", "one")
        if model == "one":
            return None
        with open(os.path.join(DEVICES_DIR, model, "layout_wide.json"), encoding="utf-8") as f:
            w, h = json.load(f)["design"]
        return w / h

    def _build_model(self):
        self.button_defs = []
        self.button_rects = {}

        def add_btn(name, label, x, y, w, h, style="light", latch_default=False, cap_label=None, sub=None):
            b = {"name": name, "label": label, "sub": sub, "x": x, "y": y, "w": w, "h": h,
                 "style": style, "latch_default": latch_default, "cap_label": cap_label}
            self.button_defs.append(b)
            self.button_rects[name] = (x, y, w, h)

        if getattr(self, "model", "one") != "one":
            self._build_model_device(add_btn)
            return
        if getattr(self, "layout_mode", "square") == "wide":
            self._build_model_wide(add_btn)
            return

        # Geometry follows the official MPC One / MPC One+ top-panel diagram (272 x 272 mm square
        # body), mapped to a square 1000 x 990 design panel. Hardware body reference: x 8..1583,
        # y 25..1584 in the diagram; design = (px - 8) * 1000/1575, (py - 25) * 990/1559.
        cols = (615.0, 697.0, 778.5, 860.5, 942.0)      # 5-column button grid centres

        # Q-LINK button (top) and the 4 pad-bank buttons (A/B, C/D) at the right edge
        add_btn("QLINK-BANK", "Q-LINK", 874.9, 215.3, 52.1, 26.7, style="dark")
        for name, label, sub, bx, by in (
                ("PAD-BANK-A", "A", "E", 834.3, 367.0), ("PAD-BANK-B", "B", "F", 916.2, 367.0),
                ("PAD-BANK-C", "C", "G", 834.3, 436.9), ("PAD-BANK-D", "D", "H", 916.2, 436.9)):
            add_btn(name, label, bx, by, 51.4, 26.7, sub=sub)

        # left column (FULL LEVEL .. NOTE REPEAT): FULL LEVEL starts at the top of pad 13,
        # NOTE REPEAT ends at the bottom of pad 1 (cap bottom = pad bottom 934.7),
        # ERASE sits near NOTE REPEAT with a gap after COPY.
        left_y = (517.5, 600.5, 683.5, 820.0, 908.0)
        for i, (name, label, sub) in enumerate((
                ("FULL-LEVEL", "FULL LEVEL", "HALF LEVEL"),
                ("SIXTEEN-LEVELS", "16 LEVELS", "NOTES"),
                ("COPY", "COPY", "DELETE"),
                ("ERASE", "ERASE", None),
                ("NOTE-REPEAT", "NOTE REPEAT", "LATCH"))):
            add_btn(name, label, 47.6, left_y[i], 44.4, 26.7, sub=sub)

        # mode row (MAIN .. NEXT SEQ), 5 buttons right of the screen
        for cx, (name, label, sub) in zip(cols, (
                ("MAIN", "MAIN", "GRID"), ("BROWSE", "BROWSE", "SAVE"),
                ("CHANNEL-MIXER", "TRACK\nMIX", "PAD MIX"), ("TRACK-MUTE", "TRACK\nMUTE", "PAD MUTE"),
                ("NEXT-SEQ", "NEXT\nSEQ", "XYFX"))):
            add_btn(name, label, cx - 24.8, 516.2, 49.5, 24.0, sub=sub)

        # MENU / SHIFT under the mode row
        add_btn("MENU", "MENU", 588.6, 598.2, 38.7, 26.7, sub="PREFS")
        add_btn("SHIFT", "SHIFT", 588.6, 680.0, 38.7, 26.7, latch_default=True)

        # TAP TEMPO with UNDO / REDO directly below it in the right-most column
        add_btn("TAP-TEMPO", "TAP\nTEMPO", cols[4] - 24.8, 595.0, 49.5, 24.0, sub="GLOBAL")
        add_btn("UNDO", "UNDO", cols[4] - 24.8, 676.0, 49.5, 24.0, sub="REDO")

        # data - / + caps below the data dial
        add_btn("DATA-MINUS", None, 716.1, 728.4, 30.5, 24.8, style="dark", cap_label="−")
        add_btn("DATA-PLUS", None, 814.1, 728.4, 30.5, 24.8, style="dark", cap_label="+")

        # step / mode row (square-ish caps, 2-line labels for the long names)
        for cx, (name, label, sub) in zip(cols, (
                ("STEP-SEQ", "STEP\nSEQ", "AUTOMATION"), ("TIMING-CORRECT", "TC", "ON/OFF"),
                ("SAMPLER", "SAMPLER", "LOOPER"), ("SAMPLE-EDIT", "SAMPLE EDIT", "Q-LINK EDIT"),
                ("PROGRAM-EDIT", "PROGRAM\nEDIT", "MIDI CTRL"))):
            add_btn(name, label, cx - 24.5, 788.6, 49.0, 40.0, sub=sub)

        # transport row (REC .. PLAY START) in the black housing at the bottom
        for cx, (name, label, style) in zip(cols, (
                ("RECORD", "REC", "red"), ("OVERDUB", "OVER DUB", "red"), ("STOP", "STOP", "dark"),
                ("PLAY", "PLAY", "dark"), ("PLAY-START", "PLAY START", "dark"))):
            add_btn(name, label, cx - 21.0, 898.0, 42.0, 33.0, style=style)

        # pads (hardware 4 x 4 grid)
        pad_colours = {
            1: "#ee4040", 2: "#e2bd45", 3: "#f08b28", 4: "#f08b28",
            5: "#ee4040", 6: "#e2bd45", 7: "#38c96a", 8: "#27b8cc",
            9: "#9950e8", 10: "#e2bd45", 11: "#2d6ee8", 12: "#2d6ee8",
            13: "#9950e8", 14: "#9950e8", 15: "#38c96a", 16: "#2d6ee8",
        }
        pad_x = (131.4, 240.7, 349.9, 458.5)
        pad_y = (517.5, 625.5, 734.1, 841.4)
        pad_w, pad_h = 94.0, 93.3
        self.pads = []
        for row, pads in enumerate(((13, 14, 15, 16), (9, 10, 11, 12), (5, 6, 7, 8), (1, 2, 3, 4))):
            for col, num in enumerate(pads):
                name = "PAD-%d" % num
                rect = (pad_x[col], pad_y[row], pad_w, pad_h)
                hx = pad_colours[num].lstrip("#")
                rgb = tuple(int(hx[i:i + 2], 16) for i in (0, 2, 4))
                self.pads.append({"name": name, "num": num, "colour": pad_colours[num], "rgb": rgb, "rect": rect})
                self.button_rects[name] = rect
        # Q-Link knobs (top-to-bottom hardware 1..4) on the right of the screen
        self.knob_centers = [(740.8, 106.4), (740.8, 218.4), (740.8, 330.2), (740.8, 442.0)]
        self.knob_r = 36.2
        self.knob_hit_r = 42.0
        self.dial_center = (780.0, 640.0)
        self.dial_r = 49.5
        self.dial_hit_r = 66.0
        # Q-Link bank LEDs above the Q-LINK button (left to right = banks 1..4)
        self.led_centers = [(868.6, 181.3), (890.2, 181.3), (911.8, 181.3), (934.1, 181.3)]
        self.led_r = 4.6

        # square layout geometry (screen enlarged into the bezel borders)
        self.design_w, self.design_h = 1000, 968
        self.screen_rect = (33.4, 80.4, 616.5, 385.3)
        self.bezel = (21.0, 72.4, 641.3, 401.3)
        self.caption_pos = (330.0, 38.0)
        self.caption_size = 17
        self.caption_text = "MPC CONTROLLER"
        self.brand_pos = (895.0, 80.0)
        self.brand_sub_pos = (895.0, 99.0)
        self.brand_size = 21
        self.bank_pos = (901.0, 326.0)
        self.bank_rules = ((822.0, 868.0), (934.0, 980.0))
        self.housing_rect = (581.0, 876.0, 403.0, 65.0)

    def _build_model_device(self, add_btn):
        """Live III / Force: geometry from devices/<model>/layout.json (see tools/ and docs/LIVE3_FORCE.md)."""
        name = "layout_wide.json" if self.layout_mode == "wide" else "layout.json"
        with open(os.path.join(DEVICES_DIR, self.model, name), encoding="utf-8") as f:
            lay = json.load(f)
        self.device_layout = lay
        self.design_w, self.design_h = int(round(lay["design"][0])), int(round(lay["design"][1]))
        self.screen_rect = tuple(lay["screen"])
        self.bezel = tuple(lay["bezel"])
        for b in lay["buttons"]:
            x, y, w, h = b["rect"]
            add_btn(b["name"], b.get("label"), x, y, w, h, style=b.get("style", "light"),
                    latch_default=(b["name"] == "SHIFT"), cap_label=b.get("cap_label"), sub=b.get("sub"))
            self.button_defs[-1].update(label_pos=b.get("label_pos", "cap"), sub_pos=b.get("sub_pos", "cap"),
                                        led=b.get("led"))
        self.pads = []
        for p in lay["pads"]:
            self.pads.append({"name": p["name"], "num": p["num"], "colour": "#000000", "rgb": (0, 0, 0),
                              "rect": tuple(p["rect"])})
            self.button_rects[p["name"]] = tuple(p["rect"])
        self.knob_centers = [tuple(k["center"]) for k in lay["knobs"]]
        self.knob_r = lay["knobs"][0]["r"]
        self.knob_hit_r = self.knob_r * 1.15
        self.knob_names = {i: k["name"] for i, k in enumerate(lay["knobs"])}
        self.touch_names = {i: k["touch"] for i, k in enumerate(lay["knobs"])}
        self._knob_angles = [0.0] * len(self.knob_centers)
        try:
            with open(os.path.join(DEVICES_DIR, self.model, "leds.json"), encoding="utf-8") as f:
                self.led_map = json.load(f)
        except Exception:
            self.led_map = {}
        self.pad_zone_count = 4 if self.model == "live3" else 1
        # physical input (the addin's /input): (kind, channel, number) -> profile name
        self.input_names = {}
        try:
            with open(self.profile_path, encoding="ascii") as f:
                for line in f:
                    line = line.split("#", 1)[0].strip()
                    if "=" not in line:
                        continue
                    name, rhs = (t.strip() for t in line.split("=", 1))
                    parts = rhs.split()
                    ch = int(parts[1]) if len(parts) > 1 else 1
                    if parts[0].startswith("cc"):
                        self.input_names[("cc", ch, int(parts[0][2:]))] = name
                    else:
                        self.input_names[("note", ch, int(parts[0]))] = name
        except Exception:
            pass
        self.pad_zones, self.seq_colours, self.dev_button_leds = {}, {}, {}
        self.qlink_dot_values, self.strip_light_values = [], []
        self.dial_center = tuple(lay["dial"]["center"])
        # layout r = outer ring; the renderer draws the ring at 67/49.5 of dial_r
        self.dial_r = lay["dial"]["r"] * 49.5 / 67.0
        self.dial_hit_r = lay["dial"]["r"]
        self.led_centers = [tuple(l["center"]) for l in lay.get("qlink_leds", [])]
        self.led_r = lay["qlink_leds"][0]["r"] if lay.get("qlink_leds") else 4.0
        px, py, pw, ph = lay["panel"]
        self.caption_pos = (px + pw / 2.0, py + 18.0) if self.model == "live3" else (px + pw / 2.0, py + 30.0)
        self.caption_size = 14
        self.caption_text = ""          # the real panels print the model name elsewhere; keep the top clear
        self.brand_pos = self.brand_sub_pos = None
        self.brand_size = 0
        self.bank_pos = None
        self.bank_rules = ()
        self.housing_rect = None

    DEVICE_TEXT = {"REC": (235, 64, 64), "OVERDUB": (235, 64, 64), "STOP": (244, 150, 40),
                   "PLAY": (84, 204, 96), "PLAY-START": (84, 204, 96)}

    def device_label_colour(self, name, level):
        """Colour of a cap's printed name: level None = no LED behind it, 0 unlit, 1 dim, 2 bright."""
        full = self.DEVICE_TEXT.get(name, (236, 236, 232))
        if level is None:
            return full
        k = (0.5 if name not in self.DEVICE_TEXT else 0.62, 0.78, 1.0)[max(0, min(2, level))]
        return tuple(int(c * k) for c in full)

    @staticmethod
    def device_led_level(value):
        """MPC's LED value as 0 off / 1 dim / 2 bright. Seen on the Live III: 0, 1, 2, 3, 4, 5, 7; 3, 5 and 7 show
        as bright (STOP when stopped, MAIN in Main mode, TC on) - a reading to confirm against the panel."""
        if value <= 0:
            return 0
        return 2 if value in (3, 5, 7) or value >= 8 else 1

    def _draw_device_label(self, d, R, b, ox, oy, colour):
        """The name printed on a cap, at design offset (ox, oy) and scale R; used for the panel and the lit text."""
        x, y, w, h = b["x"] - ox, b["y"] - oy, b["w"], b["h"]
        col = tuple(colour) + (255,)
        def fit(text, size, maxw):
            while size > 3.2:
                f = _panel_font(size * R, True)
                if d.textlength(text, font=f) <= maxw * R:
                    return f
                size -= 0.3
            return _panel_font(3.2 * R, True)
        label = b.get("label")
        lp = b.get("label_pos", "cap")
        if label is None:
            cl = b.get("cap_label") or ""
            if cl:
                f = fit(cl, min(12.0, h * 0.62), w - 4)
                if cl in ("+", "\u2212"):
                    d.text(((x + w / 2) * R, (y + h / 2) * R), cl, font=f, fill=col, anchor="mm")
                else:
                    d.text(((x + 3.0) * R, (y + 1.0) * R), cl, font=f, fill=col, anchor="la")
        elif lp == "center":
            d.text(((x + w / 2) * R, (y + h / 2) * R), label, font=fit(label, 7.0, w - 4), fill=col, anchor="mm")
        elif lp == "cap":
            words = label.split()
            size = min(5.6, h * 0.22)
            f = fit(label, size, w - 5)
            if len(words) > 1 and f.size < 4.0 * R and h > 18:   # too small on one line: use two lines
                half = (len(words) + 1) // 2
                l1, l2 = " ".join(words[:half]), " ".join(words[half:])
                f = fit(max(l1, l2, key=len), size, w - 5)
                d.text(((x + 2.5) * R, (y + 2.0) * R), l1, font=f, fill=col, anchor="la")
                d.text(((x + 2.5) * R, (y + 2.0) * R + f.size * 1.05), l2, font=f, fill=col, anchor="la")
            else:
                d.text(((x + 2.5) * R, (y + 2.0) * R), label, font=f, fill=col, anchor="la")

    def device_lit_label_image(self, b, level, sc):
        """The cap's name lit (dim or bright, with a soft glow when bright), cap-sized, transparent elsewhere."""
        from PIL import ImageFilter
        pad = 3
        W, H = int(b["w"] * sc) + 2 * pad, int(b["h"] * sc) + 2 * pad
        txt = Image.new("RGBA", (W, H), (0, 0, 0, 0))
        self._draw_device_label(ImageDraw.Draw(txt), sc, b, b["x"] - pad / sc, b["y"] - pad / sc,
                                self.device_label_colour(b["name"], level))
        if level < 2:
            return txt
        glow = txt.filter(ImageFilter.GaussianBlur(max(1.0, sc * 1.2)))
        out = Image.new("RGBA", (W, H), (0, 0, 0, 0))
        out.alpha_composite(glow)
        out.alpha_composite(glow)
        out.alpha_composite(txt)
        return out

    def _draw_device_cap(self, img, d, R, rect_px, b, sk, lbl):
        """Live III / Force caps as printed on the hardware: black caps, name in white at the top left,
        Shift function in red at the bottom; step numbers above and step functions below their caps."""
        x, y, w, h = b["x"], b["y"], b["w"], b["h"]
        radius = min(4.0, h * 0.18) * R
        if b["style"] == "dark" and b.get("cap_label") == "":
            top, bot = (30, 30, 32), (12, 12, 14)          # Force track-assign bars
        else:
            top, bot = (58, 58, 60), (26, 26, 28)
        _draw_round_gradient(img, rect_px(x, y, w, h), radius, top, bot, (6, 6, 6), 1.2 * R,
                             shadow=tuple(int(c * 0.55) for c in sk["bottom"]))
        white = (236, 236, 232, 255)
        red = (226, 58, 52, 255)
        def fit(text, size, maxw):
            while size > 3.2:
                f = _panel_font(size * R, True)
                if d.textlength(text, font=f) <= maxw * R:
                    return f
                size -= 0.3
            return _panel_font(3.2 * R, True)
        label, sub = b.get("label"), b.get("sub")
        lp, sp = b.get("label_pos", "cap"), b.get("sub_pos", "cap")
        if b.get("led") == "bar":                          # step buttons: unlit LED window in the cap
            d.rounded_rectangle(rect_px(x + w * 0.2, y + h * 0.3, w * 0.6, h * 0.3), radius=1.2 * R,
                                fill=(16, 16, 16, 255))
        if lp == "above":
            d.text(((x + w / 2) * R, (y - 4.0) * R), label, font=fit(label, 5.4, w), fill=lbl + (255,), anchor="mm")
        else:
            lit_able = b["name"] in getattr(self, "led_map", {}).get("cc", {})
            self._draw_device_label(d, R, b, 0.0, 0.0, self.device_label_colour(b["name"], 0 if lit_able else None))
        if sub:
            if sp == "below":
                d.text(((x + w / 2) * R, (y + h + 4.2) * R), sub, font=fit(sub, 4.6, w + 14),
                       fill=sk.get("sub", lbl) + (255,), anchor="mm")
            elif sp == "right":
                d.text(((x + w - 2.5) * R, (y + h - 2.0) * R), sub, font=fit(sub, 5.0, w - 5), fill=red, anchor="rd")
            else:
                d.text(((x + 2.5) * R, (y + h - 2.0) * R), sub, font=fit(sub, min(5.0, h * 0.2), w - 5), fill=red,
                       anchor="ld")

    def _render_device_extras(self, img, d, R, rect_px, sk, lbl):
        """Non-interactive parts of the Live III / Force panels: volume knob, OLED strip, touch strip,
        crossfader, speaker grille."""
        lay = getattr(self, "device_layout", None)
        if not lay:
            return
        if lay.get("grille"):
            gt, gb, go = sk.get("grille", ((30, 30, 32), (18, 18, 20), (60, 60, 62)))
            _draw_round_gradient(img, rect_px(*lay["grille"]), 10 * R, gt, gb, go, 1.5 * R, shadow=False)
        if lay.get("oled_strip"):
            _draw_round_gradient(img, rect_px(*lay["oled_strip"]), 6 * R, (24, 24, 24), (12, 12, 12),
                                 (60, 60, 60), 1.5 * R, shadow=False)
        for o in lay.get("oleds", []):
            d.rectangle(rect_px(*o["rect"]), fill=(0, 0, 0, 255), outline=(70, 70, 70, 255), width=R)
        for key in ("touch_strip", "rate_lights"):
            if lay.get(key):
                _draw_round_gradient(img, rect_px(*lay[key]["rect"]), 5 * R, (36, 36, 38), (20, 20, 22),
                                     (70, 70, 72), 1.5 * R, shadow=False)
        if lay.get("rate_lights") and getattr(self, "led_map", {}).get("strip_lights"):
            x, y, w, h = lay["rate_lights"]["rect"]       # the strip's 25 light sockets, light 1 at the bottom
            n = len(self.led_map["strip_lights"])
            r = min(w * 0.11, h / n * 0.3)
            for i in range(n):
                cy = y + h - (i + 0.5) * h / n
                _ellipse(d, (x + w * 0.22) * R, cy * R, r * R, fill=(58, 20, 18, 255))
        if lay.get("crossfader"):
            cf = lay["crossfader"]
            d.rounded_rectangle(rect_px(*cf["rect"]), radius=3 * R, fill=(10, 10, 10, 255))
            d.text((rect_px(*cf["rect"])[0] - 8 * R, rect_px(*cf["rect"])[1] + 2 * R), "A",
                   font=_panel_font(7 * R, True), fill=lbl + (255,), anchor="rm")
            d.text((rect_px(*cf["rect"])[2] + 8 * R, rect_px(*cf["rect"])[1] + 2 * R), "B",
                   font=_panel_font(7 * R, True), fill=lbl + (255,), anchor="lm")   # the cap is drawn live
        if lay.get("volume"):
            (cx, cy), r = lay["volume"]["center"], lay["volume"]["r"]
            _ellipse(d, cx * R, cy * R, r * R, fill=(25, 25, 25, 255), outline=(108, 108, 108, 255), width=2 * R)
            _ellipse(d, cx * R, cy * R, r * 0.7 * R, fill=(50, 50, 50, 255))
            d.text((cx * R, (cy + r + 7) * R), "VOLUME", font=_panel_font(7 * R, True), fill=lbl + (255,),
                   anchor="mm")

    def _build_model_wide(self, add_btn):
        """Widescreen ("expander") layout: 2000 x 900 design px; big screen centred, controls at the sides."""
        self.design_w, self.design_h = 2000, 840
        # centred vertically with the side control columns (FULL LEVEL top .. STEP SEQ bottom)
        self.screen_rect = (488.0, 112.0, 1024.0, 640.0)
        self.bezel = (466.0, 90.0, 1068.0, 688.0)
        self.caption_pos = (1000.0, 28.0)
        self.caption_size = 20
        self.caption_text = "MPC CONTROLLER"
        self.brand_pos = (1895.0, 52.0)
        self.brand_sub_pos = (1895.0, 71.0)
        self.brand_size = 20
        self.bank_pos = (1766.0, 300.0)
        self.bank_rules = ((1694.0, 1742.0), (1790.0, 1838.0))
        self.housing_rect = (54.0, 556.0, 402.0, 96.0)

        # left column buttons to the left of the pads (nudged right so the long labels fit)
        left_y = (120.0, 206.0, 292.0, 372.0, 472.0)
        for i, (name, label, sub) in enumerate((
                ("FULL-LEVEL", "FULL LEVEL", "HALF LEVEL"),
                ("SIXTEEN-LEVELS", "16 LEVELS", "NOTES"),
                ("COPY", "COPY", "DELETE"),
                ("ERASE", "ERASE", None),
                ("NOTE-REPEAT", "NOTE REPEAT", "LATCH"))):
            add_btn(name, label, 26.0, left_y[i], 42.0, 26.0, sub=sub)

        # pads 4 x 4 at the left of the screen (nudged right to leave room for the labels)
        pad_x = (88.0, 184.0, 280.0, 376.0)
        pad_y = (120.0, 218.0, 316.0, 414.0)
        pad_w, pad_h = 84.0, 84.0
        self.pads = []
        for row, pads in enumerate(((13, 14, 15, 16), (9, 10, 11, 12), (5, 6, 7, 8), (1, 2, 3, 4))):
            for col, num in enumerate(pads):
                name = "PAD-%d" % num
                rect = (pad_x[col], pad_y[row], pad_w, pad_h)
                self.pads.append({"name": name, "num": num, "colour": "#000000",
                                  "rgb": (0, 0, 0), "rect": rect})
                self.button_rects[name] = rect

        # transport row inside the dark housing under the pads
        tcols = (105.0, 183.0, 261.0, 339.0, 417.0)
        for cx, (name, label, style) in zip(tcols, (
                ("RECORD", "REC", "red"), ("OVERDUB", "OVER DUB", "red"), ("STOP", "STOP", "dark"),
                ("PLAY", "PLAY", "dark"), ("PLAY-START", "PLAY START", "dark"))):
            add_btn(name, label, cx - 24.0, 592.0, 48.0, 34.0, style=style)

        # step / mode row under the housing
        for cx, (name, label, sub) in zip(tcols, (
                ("STEP-SEQ", "STEP\nSEQ", "AUTOMATION"), ("TIMING-CORRECT", "TC", "ON/OFF"),
                ("SAMPLER", "SAMPLER", "LOOPER"), ("SAMPLE-EDIT", "SAMPLE EDIT", "Q-LINK EDIT"),
                ("PROGRAM-EDIT", "PROGRAM\nEDIT", "MIDI CTRL"))):
            add_btn(name, label, cx - 24.5, 700.0, 49.0, 40.0, sub=sub)

        # right zone: Q-Link knobs in a row at the top, then the Q-LINK button + LEDs centred,
        # then the pad-bank A/B/C/D centred below them; the remaining buttons go around the dial.
        rcols = (1602.0, 1684.0, 1766.0, 1848.0, 1930.0)

        self.knob_centers = [(1634.0 + i * 88.0, 150.0) for i in range(4)]
        self.knob_r = 30.0
        self.knob_hit_r = 37.0

        self.led_centers = [(1766.0 + (i - 1.5) * 22.0, 215.0) for i in range(4)]
        self.led_r = 4.6
        add_btn("QLINK-BANK", "Q-LINK", 1740.0, 240.0, 52.0, 26.0, style="dark")
        add_btn("PAD-BANK-A", "A", 1694.3, 320.0, 51.4, 26.7, sub="E")
        add_btn("PAD-BANK-B", "B", 1786.3, 320.0, 51.4, 26.7, sub="F")
        add_btn("PAD-BANK-C", "C", 1694.3, 386.0, 51.4, 26.7, sub="G")
        add_btn("PAD-BANK-D", "D", 1786.3, 386.0, 51.4, 26.7, sub="H")

        # mode row across the 5 columns
        for cx, (name, label, sub) in zip(rcols, (
                ("MAIN", "MAIN", "GRID"), ("BROWSE", "BROWSE", "SAVE"),
                ("CHANNEL-MIXER", "TRACK\nMIX", "PAD MIX"), ("TRACK-MUTE", "TRACK\nMUTE", "PAD MUTE"),
                ("NEXT-SEQ", "NEXT\nSEQ", "XYFX"))):
            add_btn(name, label, cx - 24.8, 470.0, 49.5, 24.0, sub=sub)

        # MENU/SHIFT left of the dial, TAP TEMPO/UNDO right of it
        add_btn("MENU", "MENU", rcols[0] - 19.35, 575.0, 38.7, 26.7, sub="PREFS")
        add_btn("SHIFT", "SHIFT", rcols[0] - 19.35, 648.0, 38.7, 26.7, latch_default=True)
        add_btn("TAP-TEMPO", "TAP\nTEMPO", rcols[4] - 24.75, 575.0, 49.5, 24.0, sub="GLOBAL")
        add_btn("UNDO", "UNDO", rcols[4] - 24.75, 648.0, 49.5, 24.0, sub="REDO")

        # data dial + +/- centred in the right zone
        self.dial_center = (1766.0, 615.0)
        self.dial_r = 48.0
        self.dial_hit_r = 64.0
        add_btn("DATA-MINUS", None, 1696.0, 730.0, 34.0, 24.0, style="dark", cap_label="\u2212")
        add_btn("DATA-PLUS", None, 1802.0, 730.0, 34.0, 24.0, style="dark", cap_label="+")

    # ------------------------------------------------------------- UI
    def _build_toolbar(self):
        self.toolbar = tk.Frame(self.root, bg=TOOLBAR_BG)
        self.toolbar.pack(fill=tk.X, side=tk.TOP)
        self.tb_main = tk.Frame(self.toolbar, bg=TOOLBAR_BG)
        self.tb_buttons = tk.Frame(self.toolbar, bg=TOOLBAR_BG)
        tk.Label(self.tb_main, text="%s  v%s" % (APP_NAME.upper(), APP_VERSION), bg=TOOLBAR_BG, fg=ACCENT,
                 font=("Segoe UI", 11, "bold")).pack(side=tk.LEFT, padx=10, pady=4)
        self.link_label = tk.Label(self.tb_main, text="\u25cf", bg=TOOLBAR_BG, fg=GREEN, font=("Segoe UI", 12))
        self.link_label.pack(side=tk.RIGHT, padx=(4, 10))
        self.tb_hint = tk.Label(self.tb_main, text="right-click holds \u00b7 F11 fullscreen",
                                bg=TOOLBAR_BG, fg=DIM, font=("Segoe UI", 8))
        self.tb_hint.pack(side=tk.RIGHT, padx=10)
        self.expander_btn = None
        self.big_screen_btn = None
        self._fullscreen_btn = None
        for text, cmd in (("OBS", self.open_obs),
                          ("Full screen", self.toggle_fullscreen),
                          ("Expand: Off", self.toggle_expander),
                          ("Big screen", self.open_big_screen),
                          ("All buttons", self.open_all_buttons),
                          ("Macros", self.open_macros),
                          ("Q-Link modes", self.open_qlink_modes),
                          ("Settings", self.open_settings),
                          ("Diagnostics", self.open_diagnostics)):
            if text == "Expand: Off":
                self.expander_btn = ToolbarButton(self.tb_buttons, text, cmd, width=96)
                self.expander_btn.pack(side=tk.LEFT, padx=2, pady=4)
            else:
                btn = ToolbarButton(self.tb_buttons, text, cmd, accent=(text == "OBS"))
                btn.pack(side=tk.LEFT, padx=2, pady=4)
                if text == "Full screen":
                    self._fullscreen_btn = btn
                elif text == "Big screen":
                    self.big_screen_btn = btn
        self.record_btn = None
        if recorder is not None:
            self.record_btn = ToolbarButton(self.tb_buttons, "Record", self.toggle_record)
            self.record_btn.pack(side=tk.LEFT, padx=2, pady=4)
        self._sync_expander_button()
        self._sync_expander_label()
        self._sync_big_screen_button()
        self._toolbar_compact = None
        self.root.bind("<Configure>", self._toolbar_configure, add="+")
        initial_compact = getattr(self, "layout_mode", "square") != "wide"
        self._apply_toolbar_layout(initial_compact)
        self._toolbar_compact = initial_compact
        self.root.after(50, self._toolbar_check_compact)

    def _sync_expander_button(self):
        btn = getattr(self, "expander_btn", None)
        if btn is None:
            return
        want = _has_wide_layout(getattr(self, "model", "one"))
        try:
            managed = bool(btn.winfo_manager())
            if want and not managed:
                anchor = getattr(self, "_fullscreen_btn", None)
                if anchor is not None:
                    btn.pack(side=tk.LEFT, padx=2, pady=4, after=anchor)
                else:
                    btn.pack(side=tk.LEFT, padx=2, pady=4)
            elif not want and managed:
                btn.pack_forget()
        except Exception:
            pass

    def _sync_expander_label(self):
        try:
            if self.expander_btn is not None:
                on = self.layout_mode == "wide"
                self.expander_btn.set_text("Expand: On" if on else "Expand: Off")
                self.expander_btn.set_latched(on)
        except Exception:
            pass

    def _sync_big_screen_button(self):
        """Big screen offers no extra detail over Fast screen, so hide it while that is on."""
        btn = getattr(self, "big_screen_btn", None)
        if btn is None:
            return
        # Remote Screen (rs) always delivers full frames, so Fast screen does not hide Big screen there.
        want = getattr(self, "rs", None) is not None or not bool(getattr(self, "screen_fast", False))
        try:
            managed = bool(btn.winfo_manager())
            if want and not managed:
                # Expand/Contract is hidden for models with one panel size (Live III).
                anchor = None
                if _has_wide_layout(getattr(self, "model", "one")):
                    exp = getattr(self, "expander_btn", None)
                    if exp is not None:
                        try:
                            shown = bool(exp.winfo_manager())
                        except Exception:
                            shown = True        # dummy widget in tests
                        if shown:
                            anchor = exp
                if anchor is None:
                    anchor = getattr(self, "_fullscreen_btn", None)
                if anchor is not None:
                    btn.pack(side=tk.LEFT, padx=2, pady=4, after=anchor)
                else:
                    btn.pack(side=tk.LEFT, padx=2, pady=4)
            elif not want and managed:
                btn.pack_forget()
        except Exception:
            pass

    def _toolbar_configure(self, event):
        if event.widget is not self.root:
            return
        compact = event.width < 1240
        if compact != self._toolbar_compact:
            self._toolbar_compact = compact
            self._apply_toolbar_layout(compact)

    def _toolbar_check_compact(self):
        try:
            compact = self.root.winfo_width() < 1240
        except Exception:
            return
        if compact != self._toolbar_compact:
            self._toolbar_compact = compact
            self._apply_toolbar_layout(compact)

    def _apply_toolbar_layout(self, compact):
        try:
            self.tb_main.pack_forget()
            self.tb_buttons.pack_forget()
        except Exception:
            pass
        if compact:
            self.tb_main.pack(side=tk.TOP, fill=tk.X)
            self.tb_buttons.pack(side=tk.TOP, fill=tk.X)
        else:
            self.tb_buttons.pack(side=tk.RIGHT)
            self.tb_main.pack(side=tk.LEFT, fill=tk.X, expand=True)

    def _build_canvas(self):
        self.canvas = tk.Canvas(self.root, bg=BG, highlightthickness=0, bd=0)
        self.canvas.pack(fill=tk.BOTH, expand=True)
        self.canvas.bind("<Configure>", self._on_canvas_configure)
        self.canvas.bind("<ButtonPress-1>", self._canvas_press)
        self.canvas.bind("<B1-Motion>", self._canvas_drag)
        self.canvas.bind("<ButtonRelease-1>", self._canvas_release)
        self.canvas.bind("<Button-3>", self._canvas_right)
        self.canvas.bind("<Motion>", self._canvas_hover)

    def _build_statusbar(self):
        bar = tk.Frame(self.root, bg="#0a0a0c")
        bar.pack(fill=tk.X, side=tk.BOTTOM)
        tk.Frame(bar, bg=CARD_EDGE, height=1).pack(fill=tk.X, side=tk.TOP)
        self.status_var = tk.StringVar(value="Connected to %s · addin %s" % (self.conn.host, self.info.get("version", "?")))
        self.status_label = tk.Label(bar, textvariable=self.status_var, bg="#0a0a0c", fg="#a9b0ba",
                                     font=("Segoe UI", 8), anchor="w", padx=10, pady=3)
        self.status_label.pack(side=tk.LEFT, fill=tk.X, expand=True)
        self.audio_status_var = tk.StringVar(value="audio: starting")
        self.audio_status_label = tk.Label(bar, textvariable=self.audio_status_var, bg="#0a0a0c",
                                           fg=MUTED, font=("Segoe UI", 8), anchor="e",
                                           padx=10, pady=3)
        self.audio_status_label.pack(side=tk.RIGHT)

    # ------------------------------------------------------- panel renderer
    def _render_panel_base(self):
        R = 3
        W, H = self.design_w * R, self.design_h * R
        img = Image.new("RGBA", (W, H), (0, 0, 0, 0))
        d = ImageDraw.Draw(img)

        def F(size, bold=True):
            return _panel_font(size * R, bold)

        def rect_px(x, y, w, h):
            return (x * R, y * R, (x + w) * R, (y + h) * R)

        LABEL_SIZE = 9.6       # primary labels and Shift pills (same size)
        LINE_H = 10.2

        # MPC faceplate (skin-dependent): near-rectangular plate ending below the transport row
        sk = self.skin
        lbl = sk.get("label", (255, 243, 233))
        outer = (3 * R, 3 * R, W - 3 * R, H - 3 * R)
        _draw_round_gradient(img, outer, 7 * R, sk["top"], sk["bottom"], sk["outline"], 3 * R, shadow=True)
        d.rounded_rectangle((9 * R, 9 * R, W - 9 * R, H - 9 * R), radius=5 * R,
                            outline=sk["inner"] + (255,), width=max(1, R // 2))

        # screen bezel + inner display area (the live screen image is drawn dynamically)
        bx, by, bw, bh = self.bezel
        if getattr(self, "device_layout", None):   # Live III / Force: a thin square frame around the picture
            sx0, sy0, sw0, sh0 = self.screen_rect
            bx, by, bw, bh = sx0 - 3.0, sy0 - 3.0, sw0 + 6.0, sh0 + 6.0
            _draw_round_gradient(img, rect_px(bx, by, bw, bh), 1.5 * R, (26, 26, 26), (12, 12, 12),
                                 (65, 65, 65), 1.2 * R, shadow=False)
        else:
            _draw_round_gradient(img, rect_px(bx, by, bw, bh), 12 * R, (26, 26, 26), (12, 12, 12),
                                 (65, 65, 65), 2 * R, shadow=False)
        sx, sy, sw_, sh_ = self.screen_rect
        d.rectangle(rect_px(sx, sy, sw_, sh_), fill=(0, 0, 0, 255))

        # panel caption (no third-party brand wordmark)
        d.text((self.caption_pos[0] * R, self.caption_pos[1] * R), self.caption_text,
               font=F(self.caption_size), fill=lbl + (255,), anchor="mm")

        # Q-Link knobs (the hardware mounts them directly on the panel, no backing plate)
        kk = self.knob_r / 36.2
        for i, (cx, cy) in enumerate(self.knob_centers):
            CX, CY = cx * R, cy * R
            r = self.knob_r * R
            _ellipse(d, CX + 2 * R, CY + 3 * R, r + 4 * kk * R, fill=sk["shadow"] + (255,))
            _ellipse(d, CX, CY, r, fill=(25, 25, 25, 255), outline=(108, 108, 108, 255), width=2 * R)
            _ellipse(d, CX, CY, r - 4 * kk * R, fill=(37, 37, 37, 255), outline=(10, 10, 10, 255), width=2 * R)
            _ellipse(d, CX, CY, r - 8 * kk * R, fill=(57, 57, 57, 255), outline=(14, 14, 14, 255), width=1.5 * R)
            _ellipse(d, CX - 2 * R, CY - 3 * R, r - 13 * kk * R, fill=(86, 86, 86, 255))
            _ellipse(d, CX + 1 * R, CY + 2 * R, r - 16 * kk * R, fill=(57, 57, 57, 255))
            _ellipse(d, CX + 2 * R, CY + 3 * R, r - 21 * kk * R, fill=(43, 43, 43, 255))
            _ellipse(d, CX, CY, 4.5 * kk * R, fill=(128, 128, 128, 255), outline=(42, 42, 42, 255), width=R)

        # Q-Link bank LEDs (sockets; highlighted dynamically) and the BANK caption
        for lx, ly in self.led_centers:
            _ellipse(d, lx * R, ly * R, (self.led_r + 1.1) * R,
                     fill=tuple(int(c * 0.8) for c in sk["outline"]) + (255,),
                     outline=tuple(int(c * 0.75) for c in sk["top"]) + (255,), width=1.5 * R)
        if self.bank_pos:
            bpx, bpy = self.bank_pos
            d.text((bpx * R, bpy * R), "BANK", font=F(9.0), fill=lbl + (255,), anchor="mm")
            for xa, xb in self.bank_rules:
                d.line((xa * R, bpy * R, xb * R, bpy * R), fill=lbl + (255,), width=max(1, int(1.4 * R)))
        self._render_device_extras(img, d, R, rect_px, sk, lbl)

        # housing behind the transport row (optional per layout)
        _ht, _hb, _ho = sk.get("housing", ((20, 20, 20), (8, 8, 8), (52, 52, 52)))
        if self.housing_rect is not None:
            hx, hy, hw, hh = self.housing_rect
            _draw_round_gradient(img, rect_px(hx, hy, hw, hh), 9 * R, _ht, _hb,
                                 _ho, 1.5 * R, shadow=False)

        # buttons: the cap sits at its measured rect; the primary label is above the cap and the
        # Shift function (black pill with red text, same font size) below it
        cap_styles = {
            "light": ((244, 239, 233), (198, 191, 184), (112, 107, 101)),
            "dark": ((86, 86, 86), (40, 40, 40), (12, 12, 12)),
            "red": ((132, 42, 42), (78, 24, 24), (26, 8, 8)),
        }
        cap_text = {"light": (23, 23, 23, 255), "dark": (240, 240, 240, 255), "red": (255, 217, 217, 255)}
        lfont = F(LABEL_SIZE)
        for b in self.button_defs:
            x, y, w, h = b["x"], b["y"], b["w"], b["h"]
            style = b["style"]
            top, bot, outl = cap_styles[style]
            radius = min(7.0, h * 0.28) * R
            if getattr(self, "model", "one") == "one":
                _draw_round_gradient(img, rect_px(x, y, w, h), radius, top, bot, outl, 1.5 * R, shadow=True)
            if getattr(self, "model", "one") != "one":
                self._draw_device_cap(img, d, R, rect_px, b, sk, lbl)
                continue
            if b["label"] is not None:
                lines = b["label"].split("\n")
                for k, line in enumerate(lines):
                    ly = y - 8.6 - (len(lines) - 1 - k) * LINE_H
                    _lc = (255, 243, 233) if b["name"] in (
                        "RECORD", "OVERDUB", "STOP", "PLAY", "PLAY-START") else lbl
                    d.text(((x + w / 2) * R, ly * R), line, font=lfont,
                           fill=_lc + (255,), anchor="mm")
                sub = b.get("sub")
                if sub:
                    cx = (x + w / 2) * R
                    cy = (y + h + 9.6) * R
                    bbox = d.textbbox((0, 0), sub, font=lfont, anchor="mm")
                    tw = bbox[2] - bbox[0]
                    pill_w = min(80.0 * R, max(24.0 * R, tw + 9.0 * R))
                    pill_h = 13.2 * R
                    d.rounded_rectangle((cx - pill_w / 2, cy - pill_h / 2,
                                         cx + pill_w / 2, cy + pill_h / 2),
                                        radius=3.4 * R, fill=(8, 8, 8, 255))
                    d.text((cx, cy - 0.4 * R), sub, font=lfont, fill=(255, 68, 68, 255), anchor="mm")
            else:
                d.text(((x + w / 2) * R, (y + h / 2) * R), b["cap_label"] or "", font=F(11.5),
                       fill=cap_text[style], anchor="mm")

        # pads: the coloured LED tiles are dynamic canvas images; the static base carries the labels
        pfont = F(8.4)
        for p in (self.pads if getattr(self, "model", "one") == "one" else ()):
            x, y, w, h = p["rect"]
            d.text(((x + w / 2) * R, (y + h + 8.0) * R), "PAD %d" % p["num"], font=pfont,
                   fill=lbl + (255,), anchor="mm")

        # data dial (infinite encoder, no pointer)
        dcx, dcy = self.dial_center[0] * R, self.dial_center[1] * R
        dk = self.dial_r / 49.5
        _ellipse(d, dcx + 2 * R, dcy + 4 * R, 69 * dk * R, fill=sk["shadow"] + (255,))
        _ellipse(d, dcx, dcy, 67 * dk * R, fill=sk["ring"] + (255,), outline=sk["ring_outline"] + (255,),
                 width=2.5 * R)
        _ellipse(d, dcx, dcy, 60 * dk * R, fill=(44, 44, 44, 255), outline=(112, 112, 112, 255), width=2 * R)
        _ellipse(d, dcx, dcy, 52 * dk * R, fill=(27, 27, 27, 255), outline=(9, 9, 9, 255), width=3 * R)
        _ellipse(d, dcx - 3 * R, dcy - 4 * R, 43 * dk * R, fill=(58, 58, 58, 255))
        _ellipse(d, dcx + 2 * R, dcy + 3 * R, 39 * dk * R, fill=(38, 38, 38, 255))
        _ellipse(d, dcx + 3 * R, dcy + 4 * R, 31 * dk * R, fill=(32, 32, 32, 255))
        _ellipse(d, dcx, dcy, 5.5 * dk * R, fill=(120, 120, 120, 255), outline=(35, 35, 35, 255),
                 width=1.2 * R)
        for i in range(16):
            a = math.radians(i * 22.5)
            d.line((dcx + 52 * dk * R * math.sin(a), dcy - 52 * dk * R * math.cos(a),
                    dcx + 59 * dk * R * math.sin(a), dcy - 59 * dk * R * math.cos(a)),
                   fill=(72, 72, 72, 255), width=max(1, int(1.4 * R)))
        return img

    # ------------------------------------------------------- canvas resize/layout
    def _on_canvas_configure(self, event):
        self._pending_canvas_size = (event.width, event.height)
        if self._resize_job is None:
            self._resize_job = self.root.after(40, self._do_resize)

    def _do_resize(self):
        self._resize_job = None
        if not self._pending_canvas_size:
            return
        w, h = self._pending_canvas_size
        if w < 20 or h < 20:
            return
        scale = min((w - 8) / self.design_w, (h - 8) / self.design_h)
        if scale <= 0:
            return
        pw = max(1, int(round(self.design_w * scale)))
        ph = max(1, int(round(self.design_h * scale)))
        self._scale = scale
        self._ox = (w - pw) // 2
        self._oy = (h - ph) // 2
        if self._panel_base_img is not None and HAVE_PIL:
            resized = self._panel_base_img.resize((pw, ph), _LANCZOS)
            self._panel_photo = ImageTk.PhotoImage(resized)
            if self._bg_item is None:
                self._bg_item = self.canvas.create_image(self._ox, self._oy, anchor="nw",
                                                         image=self._panel_photo, tags=("bg",))
            else:
                self.canvas.itemconfigure(self._bg_item, image=self._panel_photo)
                self.canvas.coords(self._bg_item, self._ox, self._oy)
        self._layout_pads()
        self._layout_button_leds()
        self._layout_dynamic()
        if getattr(self, "device_layout", None):
            self._layout_oleds()
            self._draw_fader()
        self._update_screen_photo()
        self._draw_screen_notice()

    def _px(self, x, y):
        return (self._ox + x * self._scale, self._oy + y * self._scale)

    def _load_pad_colors(self):
        pad_reset_peak()
        try:
            with open(PAD_STATE_PATH, encoding="utf-8") as f:
                data = json.load(f)
            for k, v in data.items():
                pid = int(k)
                if 1 <= pid <= 64 and isinstance(v, list) and len(v) == 3:
                    rgb = tuple(max(0, min(255, int(c))) for c in v)
                    self.pad_colors[pid] = rgb
                    pad_note_peak(rgb)
        except Exception:
            pass

    def _load_button_leds(self):
        try:
            with open(LED_STATE_PATH, encoding="utf-8") as f:
                data = json.load(f)
            for k, v in data.items():
                if k in self.button_rects:
                    self.button_leds[k] = int(v)
        except Exception:
            pass

    def _save_button_leds(self):
        try:
            with open(LED_STATE_PATH, "w", encoding="utf-8") as f:
                json.dump(dict(self.button_leds), f, indent=1)
        except Exception:
            pass

    def _save_pad_colors(self):
        try:
            with open(PAD_STATE_PATH, "w", encoding="utf-8") as f:
                json.dump({str(k): list(v) for k, v in self.pad_colors.items()}, f, indent=1)
        except Exception:
            pass

    def _layout_pads(self):
        if not HAVE_PIL or not self._scale:
            return
        self.canvas.delete("pads")
        self._pad_items = {}
        self._pad_photos = {}
        sc = self._scale
        for p in self.pads:
            x, y, w, h = p["rect"]
            w_px = max(8, int(round(w * sc)))
            h_px = max(8, int(round(h * sc)))
            if getattr(self, "device_layout", None):
                zones = self.pad_zones.get(p["name"]) or [None] * self.pad_zone_count
                photo = ImageTk.PhotoImage(pad_zone_image(zones, p["num"] if len(self.pads) <= 16 else None,
                                                          w_px, h_px))
            else:
                rgb = self.pad_colors.get(p["num"], (0, 0, 0))
                photo = pad_tile_photo(rgb, w_px, h_px)
            if photo is None:
                continue
            cx, cy = self._px(x, y)
            item = self.canvas.create_image(cx, cy, anchor="nw", image=photo, tags=("pads",))
            self._pad_items[p["num"]] = item
            self._pad_photos[p["num"]] = photo
        try:
            self.canvas.tag_raise("screen")
            self.canvas.tag_raise("latched")
            self.canvas.tag_raise("press")
            self.canvas.tag_raise("trail")
            self.canvas.tag_raise("screen_notice")
        except Exception:
            pass

    def _update_pads(self, changed=None):
        """Update only the changed pad tiles instead of rebuilding all 16 images."""
        if not HAVE_PIL or not self._scale:
            return
        items = getattr(self, "_pad_items", None)
        if not isinstance(items, dict) or len(items) != len(self.pads):
            self._layout_pads()
            return
        sc = self._scale
        changed = set(changed) if changed is not None else None
        for p in self.pads:
            pid = p["num"]
            if changed is not None and pid not in changed:
                continue
            item = items.get(pid)
            if item is None:
                continue
            x, y, w, h = p["rect"]
            w_px = max(8, int(round(w * sc)))
            h_px = max(8, int(round(h * sc)))
            rgb = self.pad_colors.get(pid, (0, 0, 0))
            photo = pad_tile_photo(rgb, w_px, h_px)
            if photo is None:
                continue
            try:
                self.canvas.itemconfigure(item, image=photo)
                self._pad_photos[pid] = photo
            except Exception:
                pass

    def _schedule_save_pad_colors(self):
        if getattr(self, "_pad_save_job", None) is not None:
            return
        try:
            self._pad_save_job = self.root.after(200, self._flush_save_pad_colors)
        except Exception:
            pass

    def _flush_save_pad_colors(self):
        self._pad_save_job = None
        self._save_pad_colors()

    PAD_MIN_SHOW = 0.045

    def _queue_pad_color(self, pid, rgb):
        """Queue a pad colour, keeping each transient flash visible for >=45 ms."""
        _pad_trace("QUEUE pad=%d rgb=%s" % (pid, rgb))
        q = self._pad_pending.get(pid)
        last_target = q[-1] if q else self.pad_colors.get(pid, (0, 0, 0))
        if rgb == last_target:
            return
        if q is None:
            q = collections.deque()
            self._pad_pending[pid] = q
        q.append(rgb)
        if len(q) > 24:
            del q[1:-1]  # pathological burst: keep the first flash and the latest state
        self._pump_pad(pid)

    def _pump_pad(self, pid):
        q = self._pad_pending.get(pid)
        if not q:
            self._pad_pending.pop(pid, None)
            return
        now = time.monotonic()
        last = self._pad_drawn_at.get(pid)
        if last is None or now - last >= self.PAD_MIN_SHOW:
            color = q.popleft()
            self.pad_colors[pid] = color
            self._pad_drawn_at[pid] = now
            self._update_pads({pid})
            _pad_trace("DRAW pad=%d rgb=%s" % (pid, color))
            self._schedule_save_pad_colors()
        if q:
            last = self._pad_drawn_at.get(pid, now)
            wait = max(0.001, self.PAD_MIN_SHOW - (time.monotonic() - last))
            if pid not in self._pad_pump_jobs:
                try:
                    self._pad_pump_jobs[pid] = self.root.after(
                        max(1, int(wait * 1000)), lambda p=pid: self._pump_pad_job(p))
                except Exception:
                    pass
        else:
            self._pad_pending.pop(pid, None)

    def _pump_pad_job(self, pid):
        self._pad_pump_jobs.pop(pid, None)
        self._pump_pad(pid)

    def _layout_button_leds(self):
        """Draw the lit overlays for buttons whose MPC LED CC state is active (2..7)."""
        if not HAVE_PIL or not self._scale:
            return
        self.canvas.delete("btleds")
        self._btn_led_photos = []
        sc = self._scale
        if getattr(self, "device_layout", None):
            self._layout_device_leds(sc)
            return
        for name, val in self.button_leds.items():
            rgb = led_colour(val, name)
            rect = self.button_rects.get(name)
            if rgb is None or not rect:
                continue
            x, y, w, h = rect
            w_px = max(8, int(round(w * sc)))
            h_px = max(8, int(round(h * sc)))
            radius_px = min(7.0, h * 0.28) * sc
            photo = button_led_photo(rgb, w_px, h_px, radius_px)
            if photo is None:
                continue
            self._btn_led_photos.append(photo)
            cx, cy = self._px(x + w / 2.0, y + h / 2.0)
            try:
                self.canvas.create_image(cx, cy, anchor="center", image=photo, tags=("btleds",))
            except Exception:
                return
        try:
            self.canvas.tag_raise("screen")
            self.canvas.tag_raise("latched")
            self.canvas.tag_raise("press")
            self.canvas.tag_raise("trail")
            self.canvas.tag_raise("screen_notice")
        except Exception:
            pass

    LIT = {"REC": (255, 60, 50), "OVERDUB": (255, 60, 50), "STOP": (255, 150, 30), "PLAY": (70, 230, 90),
           "PLAY-START": (70, 230, 90)}

    def _layout_device_leds(self, sc):
        """Live III / Force: lit buttons (MPC's LED value 1 dim, 2+ bright) and the step buttons' colour LEDs."""
        defs = {b["name"]: b for b in self.button_defs}
        for name, val in self.dev_button_leds.items():
            b = defs.get(name)
            level = self.device_led_level(val)
            if not b or level <= 0 or b.get("label_pos") == "above":
                continue
            photo = ImageTk.PhotoImage(self.device_lit_label_image(b, level, sc))
            self._btn_led_photos.append(photo)
            X, Y = self._px(b["x"], b["y"])
            self.canvas.create_image(X - 3, Y - 3, anchor="nw", image=photo, tags=("btleds",))
        for name, rgb in self.seq_colours.items():
            rect = self.button_rects.get(name)
            if not rect or rgb is None:
                continue
            x, y, w, h = rect
            if defs.get(name, {}).get("led") != "bar":     # a colour button: the cap lights up, text stays readable
                img = Image.new("RGBA", (max(1, int(w * sc)), max(1, int(h * sc))), (0, 0, 0, 0))
                ImageDraw.Draw(img).rounded_rectangle((0, 0, img.width - 1, img.height - 1),
                                                      radius=max(1, int(min(4.0, h * 0.18) * sc)),
                                                      fill=tuple(rgb) + (150,))
                photo = ImageTk.PhotoImage(img)
                self._btn_led_photos.append(photo)
                X, Y = self._px(x, y)
                self.canvas.create_image(X, Y, anchor="nw", image=photo, tags=("btleds",))
                continue
            X0, Y0 = self._px(x + w * 0.2, y + h * 0.3)
            X1, Y1 = self._px(x + w * 0.8, y + h * 0.6)
            self.canvas.create_rectangle(X0, Y0, X1, Y1, fill="#%02x%02x%02x" % rgb, outline="", tags=("btleds",))
        for i, val in enumerate(self.qlink_dot_values):
            if val > 0 and i < len(self.led_centers):
                cx, cy = self.led_centers[i]
                r = self.led_r
                k = 0.45 + 0.55 * min(1.0, val / 3.0) if val <= 3 else 0.45 + 0.55 * min(1.0, val / 127.0)
                X0, Y0 = self._px(cx - r, cy - r)
                X1, Y1 = self._px(cx + r, cy + r)
                self.canvas.create_oval(X0, Y0, X1, Y1, fill="#%02x%02x%02x" % (int(255 * k), int(40 * k), int(30 * k)),
                                        outline="", tags=("btleds",))
        rl = self.device_layout.get("rate_lights")
        if rl and self.strip_light_values:
            x, y, w, h = rl["rect"]
            n = len(self.strip_light_values)
            r = min(w * 0.11, h / n * 0.3)
            for i, val in enumerate(self.strip_light_values):        # light 1 at the bottom
                if val <= 0:
                    continue
                cy = y + h - (i + 0.5) * h / n
                cx = x + w * 0.22
                k = 0.35 + 0.65 * min(1.0, val / 127.0)
                X0, Y0 = self._px(cx - r, cy - r)
                X1, Y1 = self._px(cx + r, cy + r)
                self.canvas.create_oval(X0, Y0, X1, Y1, fill="#%02x%02x%02x" % (int(255 * k), int(36 * k), int(28 * k)),
                                        outline="", tags=("btleds",))
        try:
            self.canvas.tag_raise("latched")
            self.canvas.tag_raise("press")
        except Exception:
            pass

    NO_PANEL_ROUTES = ("This MPC Remote add-in has no panel-state routes: buttons, pads and knobs work, but the "
                       "lights, Q-Link displays, crossfader, touch strip and hardware trail need mpc-addin-remote with "
                       "/leds, /input, /oleds and /set (jacob-sabella/mpc-addin-remote#12)")

    def _device_led_loop(self):
        """Live III / Force: poll the addin's /leds, /input and /oleds and mirror the panel."""
        st = {"leds": None, "oled": None, "pos": None, "input": True,
              "oleds": bool(getattr(self, "device_layout", None) and self.device_layout.get("oleds"))}
        while not self._closing:
            wait = self._poll_device_state(st)
            if wait is None:
                return
            time.sleep(wait)

    def _poll_device_state(self, st):
        """One polling round. Returns the seconds to wait before the next, or None to stop (no such routes)."""
        if st["oleds"]:
            try:
                oj = json.loads(self.conn.get("/oleds", timeout=3.0))
                if oj.get("serial") != st["oled"]:
                    st["oled"] = oj.get("serial")
                    self.post(lambda oj=oj: self._apply_oleds(oj))
            except Exception as e:
                if "404" in str(e):
                    st["oleds"] = False
        if st["input"]:
            try:
                q = "/input" if st["pos"] is None else "/input?since=%d" % st["pos"]
                ij = json.loads(self.conn.get(q, timeout=3.0))
                st["pos"] = ij.get("pos", st["pos"])
                if ij.get("events"):
                    self.post(lambda ev=ij["events"]: self._apply_input(ev))
            except Exception as e:
                if "404" in str(e):
                    st["input"] = False
        try:
            js = json.loads(self.conn.get("/leds", timeout=3.0))
        except Exception as e:
            if "404" in str(e):
                self.panel_routes = False
                self.post(lambda: self.set_status(self.NO_PANEL_ROUTES, error=True))
                return None
            return 1.0
        self.panel_routes = True
        if js.get("serial") != st["leds"]:
            st["leds"] = js.get("serial")
            self.post(lambda js=js: self._apply_device_leds(js))
        return 0.12

    def _apply_input(self, events):
        """Live III / Force: physical presses and turns from the addin's /input. Presses draw the hardware
        click trail (Settings > Click trail); turns spin the knobs and the data wheel."""
        knob_index = {n: i for i, n in self.knob_names.items()}
        now = time.monotonic()
        for st, d1, d2 in events:
            kind, ch = st >> 4, (st & 15) + 1
            if kind in (8, 9):
                name = self.input_names.get(("note", ch, d1))
                if name and kind == 9 and d2 > 0 and self.trail_enabled and self.trail_hardware:
                    self._trigger_hardware_trail(name, fast=True, now=now)
            elif kind == 11:
                name = self.input_names.get(("cc", ch, d1))
                delta = d2 if d2 <= 0x40 else d2 - 0x80
                if name in knob_index:
                    i = knob_index[name]
                    self._knob_angles[i] = (self._knob_angles[i] + delta * 5.0) % 360.0
                    self._update_knob_pointer(i)
                elif name == "WHEEL":
                    self._dial_angle = (self._dial_angle + delta * 12.0) % 360.0
                    self._update_dial_pointer()
                if name and self.trail_enabled and self.trail_hardware:
                    self._trigger_hardware_trail(name, fast=True, now=now)

    def _apply_oleds(self, oj):
        """The Force's Q-Link displays: 4 pages x 128 column bytes each (bit 0 = top row) -> 128 x 32 pictures."""
        pics = []
        for hexs in oj.get("pages", []):
            raw = bytes.fromhex(hexs.strip())
            img = Image.new("L", (128, 32), 0)
            px = img.load()
            for p in range(4):
                for x in range(128):
                    v = raw[p * 128 + x] if p * 128 + x < len(raw) else 0
                    if v:
                        for b in range(8):
                            if v >> b & 1:
                                px[x, p * 8 + b] = 235
            pics.append(img)
        self.oled_pics = pics
        self._layout_oleds()

    def _fader_to(self, bx):
        cf = self.device_layout["crossfader"]
        tx, ty, tw, th = cf["rect"]
        v = int(round(max(0.0, min(1.0, (bx - tx) / tw)) * 127))
        if v == getattr(self, "fader_value", None):
            return
        self.fader_value = v
        self._draw_fader()
        self.set_status("Crossfader %d" % v)
        self._fader_pending = v
        if not getattr(self, "_fader_busy", False):
            self._fader_busy = True
            self.submit(self._fader_send, self._fader_sent)

    def _fader_send(self):
        v = self._fader_pending
        self.conn.set_value("CROSSFADER", v)
        return v

    def _fader_sent(self, sent, err):
        self._fader_busy = False
        if err is not None:
            self.set_status(self.NO_PANEL_ROUTES if "404" in str(err) else "Crossfader failed: %s" % err, error=True)
        elif self._fader_pending != sent:          # moved on while sending: send the latest
            self._fader_busy = True
            self.submit(self._fader_send, self._fader_sent)

    def _strip_to(self, by):
        """Touch strip: bottom = 0, top = 16383 (Akai's docs leave the direction open), MSB then LSB."""
        tx, ty, tw, th = self.device_layout["touch_strip"]["rect"]
        pos = int(round(max(0.0, min(1.0, (ty + th - by) / th)) * 16383))
        pos &= 0x3FF0                                  # MPC uses the top 10 bits only
        if pos == getattr(self, "strip_value", None):
            return
        self.strip_value = pos
        self.canvas.delete("strip")
        X0, Y = self._px(tx, ty + th - pos / 16383.0 * th)
        X1, _ = self._px(tx + tw, ty)
        self.canvas.create_line(X0 + 2, Y, X1 - 2, Y, fill="#f2eadc", width=max(2, int(self._scale * 1.5)),
                                tags=("strip",))
        self._strip_pending = pos
        if not getattr(self, "_strip_busy", False):
            self._strip_busy = True
            self.submit(self._strip_send, self._strip_sent)

    def _strip_send(self):
        v = self._strip_pending
        self.conn.set_value("TOUCH-STRIP", v >> 7)
        self.conn.set_value("TOUCH-STRIP-LSB", v & 127)
        return v

    def _strip_sent(self, sent, err):
        self._strip_busy = False
        if err is not None:
            self.set_status(self.NO_PANEL_ROUTES if "404" in str(err) else "Touch strip failed: %s" % err, error=True)
        elif self._strip_pending != sent:
            self._strip_busy = True
            self.submit(self._strip_send, self._strip_sent)

    def _draw_fader(self):
        cf = (getattr(self, "device_layout", None) or {}).get("crossfader")
        if not cf or not self._scale:
            return
        self.canvas.delete("fader")
        tx, ty, tw, th = cf["rect"]
        cx, cy, cw, ch = cf["cap"]
        v = getattr(self, "fader_value", 64)
        x0 = tx + v / 127.0 * tw - cw / 2.0
        X0, Y0 = self._px(x0, cy)
        X1, Y1 = self._px(x0 + cw, cy + ch)
        self.canvas.create_rectangle(X0, Y0, X1, Y1, fill="#4a4a4c", outline="#0c0c0c",
                                     width=max(1, int(self._scale)), tags=("fader",))
        XM, _ = self._px(x0 + cw / 2.0, cy)
        self.canvas.create_line(XM, Y0 + 3, XM, Y1 - 3, fill="#d8d8d8", width=max(1, int(self._scale)), tags=("fader",))

    def _layout_oleds(self):
        if not HAVE_PIL or not self._scale or not getattr(self, "oled_pics", None):
            return
        self.canvas.delete("oleds")
        self._oled_photos = []
        for pic, o in zip(self.oled_pics, self.device_layout.get("oleds", [])):
            x, y, w, h = o["rect"]
            W, H = max(1, int(w * self._scale)), max(1, int(h * self._scale))
            # 128 x 32 is 4:1; the drawn window is wider: keep the aspect, centred
            k = min(W / 128.0, H / 32.0)
            # pixel text: blow up with hard edges first, then smooth down to the window, so it stays crisp
            big = pic.resize((512, 128), Image.NEAREST)
            img = big.resize((max(1, int(128 * k)), max(1, int(32 * k))), _LANCZOS).convert("RGB")
            photo = ImageTk.PhotoImage(img)
            self._oled_photos.append(photo)
            X, Y = self._px(x + w / 2.0, y + h / 2.0)
            self.canvas.create_image(X, Y, anchor="center", image=photo, tags=("oleds",))

    def _apply_device_leds(self, js):
        cc = js.get("cc", {})
        rgb = js.get("rgb", {})
        m = self.led_map
        self.dev_button_leds = {name: int(cc.get("1:%d" % n, 0)) for name, n in m.get("cc", {}).items()}
        self.pad_zones = {name: [led7(rgb[str(i)]) if str(i) in rgb else None for i in ids]
                          for name, ids in m.get("pad_ids", {}).items()}
        self.seq_colours = {name: led7(rgb[str(i)]) if str(i) in rgb else None
                            for name, i in m.get("seq_ids", {}).items()}
        self.qlink_dot_values = [int(cc.get("1:%d" % n, 0)) for n in m.get("qlink_dots", [])]
        self.strip_light_values = [int(cc.get("1:%d" % n, 0)) for n in m.get("strip_lights", [])]
        self._layout_pads()
        self._layout_button_leds()

    def _layout_dynamic(self):
        if not self._scale:
            return
        self.canvas.delete("dyn")
        self.canvas.delete("latched")
        self._knob_lines = []
        self._dial_line = None
        self._led_items = []
        self._knob_ticks = []
        self._dial_ticks = []
        self._dial_marker = None
        sc = self._scale
        sk = self.skin
        sock_fill = "#%02x%02x%02x" % tuple(int(c * 0.8) for c in sk["outline"])
        sock_outl = "#%02x%02x%02x" % tuple(int(c * 0.75) for c in sk["top"])
        for i in range(len(self.led_centers)):
            lx, ly = self._px(*self.led_centers[i])
            r = max(2.0, self.led_r * sc)
            item = self.canvas.create_oval(lx - r, ly - r, lx + r, ly + r, fill=sock_fill,
                                           outline=sock_outl, width=max(1, int(round(1.2 * sc))), tags=("dyn",))
            self._led_items.append(item)
        self._update_leds()

        # Q-Link knobs: infinite encoders, so show motion instead of an absolute pointer:
        # rotating knurl ridges + a bright marker tick that spins with the drag.
        ridge_col = "#5a5a5a"
        for i, (cx, cy) in enumerate(self.knob_centers):
            X, Y = self._px(cx, cy)
            n = 14
            items = []
            for k in range(n):
                it = self.canvas.create_line(X, Y, X, Y, fill=ridge_col,
                                             width=max(1, int(round(1.8 * sc))), capstyle=tk.ROUND, tags=("dyn",))
                items.append(it)
            mk = self.canvas.create_line(X, Y, X, Y, fill="#f2eadc",
                                         width=max(1, int(round(2.4 * sc))), capstyle=tk.ROUND, tags=("dyn",))
            self._knob_ticks.append((items, mk))
            self._update_knob_pointer(i)

        # data dial: same idea, 16 rotating ticks + bright marker
        X, Y = self._px(*self.dial_center)
        for k in range(16):
            it = self.canvas.create_line(X, Y, X, Y, fill="#6a6a6a",
                                         width=max(1, int(round(1.6 * sc))), capstyle=tk.ROUND, tags=("dyn",))
            self._dial_ticks.append(it)
        self._dial_marker = self.canvas.create_line(X, Y, X, Y, fill="#f2eadc",
                                                    width=max(1, int(round(2.6 * sc))), capstyle=tk.ROUND, tags=("dyn",))
        self._update_dial_pointer()
        self._refresh_latched_outlines()

    def _update_knob_pointer(self, i):
        if not self._scale or i >= len(self._knob_ticks):
            return
        items, mk = self._knob_ticks[i]
        cx, cy = self.knob_centers[i]
        X, Y = self._px(cx, cy)
        r = self.knob_r * self._scale
        a0 = self._knob_angles[i]
        n = len(items)
        for k, it in enumerate(items):
            a = math.radians(a0 + k * 360.0 / n)
            self.canvas.coords(it, X + r * 0.66 * math.sin(a), Y - r * 0.66 * math.cos(a),
                               X + r * 0.90 * math.sin(a), Y - r * 0.90 * math.cos(a))
        a = math.radians(a0)
        self.canvas.coords(mk, X + r * 0.84 * math.sin(a), Y - r * 0.84 * math.cos(a),
                           X + r * 0.99 * math.sin(a), Y - r * 0.99 * math.cos(a))

    def _update_dial_pointer(self):
        if not self._scale or not self._dial_ticks:
            return
        X, Y = self._px(*self.dial_center)
        r = self.dial_r * self._scale
        a0 = self._dial_angle
        for k, it in enumerate(self._dial_ticks):
            a = math.radians(a0 + k * 22.5)
            self.canvas.coords(it, X + r * 1.05 * math.sin(a), Y - r * 1.05 * math.cos(a),
                               X + r * 1.19 * math.sin(a), Y - r * 1.19 * math.cos(a))
        if self._dial_marker is not None:
            a = math.radians(a0)
            self.canvas.coords(self._dial_marker, X + r * 1.04 * math.sin(a), Y - r * 1.04 * math.cos(a),
                               X + r * 1.20 * math.sin(a), Y - r * 1.20 * math.cos(a))

    def _update_leds(self):
        for i, item in enumerate(self._led_items):
            if self.qlink_bank == i + 1:
                self.canvas.itemconfigure(item, fill="#ff3b30", outline="#ff9b94")
            else:
                self.canvas.itemconfigure(item, fill="#3a0b0e", outline="#7a1a1e")

    def _set_qlink_bank(self, bank):
        if bank not in (1, 2, 3, 4):
            return
        if bank != self.qlink_bank:
            self.qlink_bank = bank
            try:
                with open(BANK_STATE_PATH, "w", encoding="ascii") as f:
                    f.write("%d\n" % bank)
            except Exception:
                pass
        self._update_leds()

    @staticmethod
    def _parse_usbmon_line(line):
        """Compatibility helper: bank LED CC (0x5A..0x5D) from one USB-MIDI CC packet."""
        ev = App._usbmon_events(line, {"sysex": bytearray()})
        for e in ev:
            if e[0] == "bank":
                return e[1]
        return None

    @staticmethod
    def _parse_pad_color_sysex(msg):
        # F0 47 7F <model> 65 <len MSB> <len LSB> [ID R G B]... F7
        if len(msg) < 12 or msg[0] != 0xF0 or msg[1] != 0x47 or msg[4] != 0x65:
            return None
        length = (msg[5] << 7) | msg[6]
        data = msg[7:7 + length]
        out = []
        for i in range(0, len(data) - 3, 4):
            pid = data[i] + 1
            r = data[i + 1] & 0x7F
            g = data[i + 2] & 0x7F
            b = data[i + 3] & 0x7F
            if 1 <= pid <= 64:
                out.append((pid, r, g, b))
        return out or None

    @staticmethod
    def _usbmon_events(line, state):
        """Decode one usbmon OUT line into ('bank', n) / ('pads', [(pad,r,g,b), ...]) events."""
        events = []
        if " Bo:" not in line or "=" not in line:
            return events
        data = line.split("=", 1)[1].strip().replace(" ", "").lower()
        for i in range(0, len(data) - 7, 8):
            tok = data[i:i + 8]
            if len(tok) != 8:
                continue
            try:
                b0 = int(tok[0:2], 16)
            except Exception:
                continue
            cin = b0 & 0x0F
            try:
                if cin == 4:
                    state["sysex"].extend(bytes.fromhex(tok[2:8]))
                elif cin in (5, 6, 7):
                    n = {5: 1, 6: 2, 7: 3}[cin]
                    state["sysex"].extend(bytes.fromhex(tok[2:2 + 2 * n]))
                    msg = bytes(state["sysex"])
                    state["sysex"].clear()
                    pads = App._parse_pad_color_sysex(msg)
                    if pads:
                        events.append(("pads", pads))
                elif cin == 0x0B:
                    st = int(tok[2:4], 16)
                    cc = int(tok[4:6], 16)
                    val = int(tok[6:8], 16)
                    if st == 0xB0 and 90 <= cc <= 93 and val > 0:
                        events.append(("bank", cc - 89))
            except Exception:
                state["sysex"].clear()
        return events

    @staticmethod
    def _usbmidi_events(data, state):
        """Decode USB-MIDI 4-byte event packets (binary usbmon data) into bank/pad events."""
        events = []
        for i in range(0, len(data) - 3, 4):
            b0, b1, b2, b3 = data[i], data[i + 1], data[i + 2], data[i + 3]
            cin = b0 & 0x0F
            try:
                if cin == 4:
                    state["sysex"].extend((b1, b2, b3))
                elif cin in (5, 6, 7):
                    n = cin - 4
                    state["sysex"].extend((b1, b2, b3)[:n])
                    msg = bytes(state["sysex"])
                    state["sysex"].clear()
                    pads = App._parse_pad_color_sysex(msg)
                    if pads:
                        events.append(("pads", pads))
                elif cin == 0x0B:
                    if b1 == 0xB0:
                        events.append(("cc", b2, b3))
                        if 90 <= b2 <= 93 and b3 > 0:
                            events.append(("bank", b2 - 89))
            except Exception:
                state["sysex"].clear()
        return events

    @staticmethod
    def _usbmidi_input_events(data):
        """Decode USB-MIDI packets from the control surface into ('kind', number, ch, value)."""
        out = []
        for i in range(0, len(data) - 3, 4):
            b0, b1, b2, b3 = data[i], data[i + 1], data[i + 2], data[i + 3]
            cin = b0 & 0x0F
            if cin == 0x0B and (b1 & 0xF0) == 0xB0:
                out.append(("cc", b2, (b1 & 0x0F) + 1, b3))
            elif cin == 0x09 and (b1 & 0xF0) == 0x90 and b3 > 0:
                out.append(("note", b2, (b1 & 0x0F) + 1, b3))
        return out

    @staticmethod
    def _usbmon_binary_line(line, state):
        """Parse one usbmon_reader line: OUT (S) LED/pad writes or IN (C) hardware controls."""
        parts = line.split()
        if len(parts) < 7:
            return []
        typ = parts[0]
        try:
            ep = int(parts[2])
            status = int(parts[4])
            data = bytes.fromhex(parts[6])
        except Exception:
            return []
        if typ == "S" and not (ep & 0x80):
            return App._usbmidi_events(data, state)
        if typ == "C" and (ep & 0x80) and status == 0:
            return [("hw",) + ev for ev in App._usbmidi_input_events(data)]
        return []

    def _apply_state_dump(self, text):
        """Apply the daemon's cached LED/pad state (lines 'L cc val' / 'P id r g b')."""
        leds_changed = False
        pads_changed = False
        bank = None
        for line in text.splitlines():
            parts = line.split()
            if len(parts) == 3 and parts[0] == "L":
                try:
                    cc, val = int(parts[1]), int(parts[2])
                except ValueError:
                    continue
                if 90 <= cc <= 93 and val > 0:
                    bank = cc - 89
                name = self.led_names.get(cc)
                if name and name in self.button_rects:
                    if self.button_leds.get(name) != val:
                        self.button_leds[name] = val
                        leds_changed = True
            elif len(parts) == 5 and parts[0] == "P":
                try:
                    pid, r, g, b = (int(x) for x in parts[1:5])
                except ValueError:
                    continue
                if 1 <= pid <= 64:
                    rgb = (min(255, int(round(r * 255 / 127.0))),
                           min(255, int(round(g * 255 / 127.0))),
                           min(255, int(round(b * 255 / 127.0))))
                    if self.pad_colors.get(pid) != rgb:
                        self.pad_colors[pid] = rgb
                        pad_note_peak(rgb)
                        pads_changed = True
        if bank:
            self._set_qlink_bank(bank)
        if pads_changed:
            self._save_pad_colors()
            self._layout_pads()
        if leds_changed:
            self._save_button_leds()
            self._layout_button_leds()

    def _sync_remote_state(self):
        """On startup fetch the full LED/pad state from the MPC-side collector daemon.

        The MPC only sends LED CCs / pad colours when they change, so the app alone cannot
        know the state at launch. A tiny daemon (same usbmon_reader binary, --daemon) keeps
        listening on the MPC all the time and caches the latest state in /tmp/mpc_ctrl_state;
        the app starts it if needed and reads the snapshot, then continues live.
        """
        target = "%s@%s" % (self.conn.user, self.conn.host)
        cmd = ("S=/tmp/mpc_ctrl_state; P=$S.pid; "
               "if [ ! -f $P ] || ! kill -0 $(cat $P) 2>/dev/null; then "
               "nohup %s --daemon $S >/dev/null 2>&1 & echo $! > $P; sleep 0.3; fi; "
               "%s --dump $S 2>/dev/null" % (USBMON_REMOTE_PATH, USBMON_REMOTE_PATH))
        try:
            r = subprocess.run(["ssh", *SSH_OPTS, target, cmd], capture_output=True,
                               timeout=15, creationflags=_no_window())
            text = (r.stdout or b"").decode("utf-8", "ignore")
            if text.strip():
                self.post(lambda t=text: self._apply_state_dump(t))
        except Exception:
            pass

    def _ensure_usbmon_reader(self):
        """Upload the usbmon binary-API reader helper to the MPC once (or when its size changes)."""
        try:
            local_size = os.path.getsize(USBMON_BIN_PATH)
        except Exception:
            return False
        target = "%s@%s" % (self.conn.user, self.conn.host)
        try:
            out = subprocess.run(["ssh", *SSH_OPTS, target,
                                  "stat -c %%s %s 2>/dev/null || echo 0" % USBMON_REMOTE_PATH],
                                 capture_output=True, timeout=15,
                                 creationflags=_no_window()).stdout.decode("ascii", "ignore").strip()
            if out == str(local_size):
                return True
        except Exception:
            pass
        try:
            with open(USBMON_BIN_PATH, "rb") as f:
                blob = f.read()
            proc = subprocess.run(["ssh", *SSH_OPTS, target,
                                   "kill $(cat /tmp/mpc_ctrl_state.pid) 2>/dev/null; "
                                   "rm -f /tmp/mpc_ctrl_state.pid /tmp/mpc_ctrl_state; "
                                   "cat > %s && chmod +x %s" % (USBMON_REMOTE_PATH, USBMON_REMOTE_PATH)],
                                  input=blob, capture_output=True, timeout=30,
                                  creationflags=_no_window())
            return proc.returncode == 0
        except Exception:
            return False

    def _handle_usbmon_events(self, events):
        leds_changed = False
        peak_changed = False
        for e in events:
            if e[0] == "bank":
                self._set_qlink_bank(e[1])
            elif e[0] == "cc":
                name = self.led_names.get(e[1])
                if name and name in self.button_rects:
                    if self.button_leds.get(name) != e[2]:
                        self.button_leds[name] = e[2]
                        leds_changed = True
            elif e[0] == "pads":
                for pid, r, g, b in e[1]:
                    rgb = (min(255, int(round(r * 255 / 127.0))),
                           min(255, int(round(g * 255 / 127.0))),
                           min(255, int(round(b * 255 / 127.0))))
                    if pad_note_peak(rgb):
                        peak_changed = True
                    self._queue_pad_color(pid, rgb)
            elif e[0] == "hw":
                kind, number, channel, value = e[1], e[2], e[3], e[4]
                name = getattr(self, "hw_msg_map", {}).get((kind, number, channel), "")
                if name:
                    self._trigger_hardware_trail(name, fast=True)
        if peak_changed:
            self._update_pads()
        if leds_changed:
            self._save_button_leds()
            self._layout_button_leds()

    # ------------------------------------------------- hardware trail
    def _mark_local_action(self, *names):
        now = time.monotonic()
        for n in names:
            if n:
                self._local_action_times[n] = now

    def _is_recent_local_action(self, name):
        t = self._local_action_times.get(name)
        if t is None:
            return False
        # button_listen batches a 1 s window before replying, so allow for that delay
        if time.monotonic() - t > 1.6:
            self._local_action_times.pop(name, None)
            return False
        return True

    def _trail_point_for_control(self, name):
        """Canvas coordinates for a panel control named like buttons.conf / button_listen output."""
        if not self._scale:
            return None
        rect = self.button_rects.get(name)
        if rect:
            x, y, w, h = rect
            return self._px(x + w / 2.0, y + h / 2.0)
        if name.startswith("PAD-"):
            try:
                num = int(name[4:])
            except ValueError:
                return None
            for p in self.pads:
                if p["num"] == num:
                    x, y, w, h = p["rect"]
                    return self._px(x + w / 2.0, y + h / 2.0)
            return None
        base = name[:-6] if name.endswith("-TOUCH") else name
        for idx, kn in KNOB_NAMES.items():
            if base == kn and getattr(self, "model", "one") == "one":
                cx, cy = self.knob_centers[idx]
                return self._px(cx, cy)
        if getattr(self, "device_layout", None):          # Live III / Force names: QLINKn (touch), QLINKn-TURN
            for idx in range(len(self.knob_centers)):
                if name in (self.knob_names.get(idx), self.touch_names.get(idx)):
                    cx, cy = self.knob_centers[idx]
                    return self._px(cx, cy)
            if name == "WHEEL":
                cx, cy = self.dial_center
                return self._px(cx, cy)
        if base in ("DIAL", "CURSOR-CENTRE", "CURSOR-CENTRE-2"):
            cx, cy = self.dial_center
            return self._px(cx, cy)
        return None

    @staticmethod
    def _parse_button_listen(text):
        """Parse mpc-addin-remote button_listen text into (kind, number, action, value, name) tuples."""
        out = []
        for line in (text or "").splitlines():
            s = line.strip()
            m = re.match(r'^ch(\d+)\s+(note|cc)\s+(\d+)\s+(down|up|value)\s+(?:vel\s+)?(\d+)'
                         r'(?:\s+=\s+(.+?))?\s*$', s)
            if not m:
                continue
            out.append((m.group(2), int(m.group(3)), m.group(4), int(m.group(5)),
                        (m.group(6) or "").strip()))
        return out

    def _trigger_hardware_trail(self, name, fast=False, now=None):
        """Draw the hardwire trail marker for one physical control event."""
        if not name:
            return
        now = time.monotonic() if now is None else now
        if self._is_recent_local_action(name):
            return
        base = name[:-6] if name.endswith("-TOUCH") else name
        if base != name and self._is_recent_local_action(base):
            return
        if fast:
            self._hw_fast_last[name] = now
        elif now - self._hw_fast_last.get(name, 0.0) < 1.4:
            return  # the live USB tap already showed this press; skip the 1 s listener copy
        last = self._hw_trail_last.get(name, 0.0)
        if now - last < 0.06:
            return
        pt = self._trail_point_for_control(name)
        if not pt:
            return
        self._hw_trail_last[name] = now
        self._add_trail(pt[0], pt[1], "hardware")

    def _handle_hardware_events(self, events):
        now = time.monotonic()
        for kind, number, action, value, name in events:
            if not name:
                continue
            if kind == "note" and (action != "down" or value <= 0):
                continue
            if kind == "cc" and action != "value":
                continue
            self._trigger_hardware_trail(name, fast=False, now=now)

    def _hardware_listen_loop(self):
        """Fallback listener for real hardware controls; the live USB tap draws trails first."""
        while not self._closing:
            if not (self.trail_enabled and self.trail_hardware):
                time.sleep(0.4)
                continue
            try:
                text = self.conn.mcp_call("button_listen", {"duration_ms": 1000}, timeout=8.0)
            except Exception:
                time.sleep(1.5)
                continue
            evs = self._parse_button_listen(text)
            if evs and not self._closing:
                self.post(lambda e=evs: self._handle_hardware_events(e))

    def _led_monitor_loop(self):
        """Read MPC front-panel LED/pad USB-MIDI writes: Q-Link bank and pad RGB colours.

        Uses the usbmon binary API helper (usbmon_reader) because the debugfs text API truncates
        URB data (only the first 32 bytes of a 64-byte transfer), which dropped pad-colour SysEx
        messages beyond the first two per URB. Falls back to the text API if the helper is missing.
        """
        target = "%s@%s" % (self.conn.user, self.conn.host)
        have_bin = self._ensure_usbmon_reader()
        if have_bin:
            self._sync_remote_state()
        while not self._closing:
            proc = None
            try:
                if have_bin:
                    argv = ["ssh", *SSH_OPTS, target, USBMON_REMOTE_PATH]
                else:
                    argv = ["ssh", *SSH_OPTS, target, "cat /sys/kernel/debug/usb/usbmon/1u"]
                proc = subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                                        creationflags=_no_window())
                self._led_proc = proc
                state = {"sysex": bytearray()}
                for raw in proc.stdout:
                    if self._closing:
                        break
                    line = raw.decode("utf-8", "ignore")
                    if have_bin:
                        events = self._usbmon_binary_line(line, state)
                    else:
                        events = self._usbmon_events(line, state)
                    if events:
                        self.post(lambda evs=events: self._handle_usbmon_events(evs))
                if have_bin and not self._closing:
                    # helper exited (e.g. /dev/usbmon1 unavailable): fall back to the text API
                    have_bin = False
            except Exception:
                pass
            finally:
                if proc is not None:
                    try:
                        if proc.poll() is None:
                            proc.terminate()
                    except Exception:
                        pass
                self._led_proc = None
            if not self._closing:
                time.sleep(0.2)

    def _refresh_latched_outlines(self):
        try:
            self.canvas.delete("latched")
        except Exception:
            return
        if not self._scale:
            return
        sc = self._scale
        for name in list(self.latched):
            rect = self.button_rects.get(name)
            if not rect:
                continue
            x, y, w, h = rect
            x0, y0 = self._px(x - 2, y - 2)
            x1, y1 = self._px(x + w + 2, y + h + 2)
            self.canvas.create_rectangle(x0, y0, x1, y1, outline="#ffab3d",
                                         width=max(2, int(round(2.5 * sc))), tags=("latched",))

    # ------------------------------------------------------- screen stream
    def _screen_stream_params(self):
        fast = bool(getattr(self, "screen_fast", False))
        half = 1 if (fast or not HAVE_PIL) else 0
        fps = SCREEN_FAST_FPS if fast else SCREEN_FULL_FPS
        return half, fps

    def _close_screen_stream(self):
        resp = getattr(self, "_screen_resp", None)
        if resp is None:
            return
        try:
            sock = resp.fp.raw._sock
            try:
                sock.shutdown(socket.SHUT_RDWR)
            except Exception:
                pass
            sock.close()
        except Exception:
            pass
        try:
            resp.close()
        except Exception:
            pass

    def _set_screen_notice(self, title, detail="", error=False):
        """Show a message over the virtual touch screen (connection/stream errors)."""
        self._screen_notice = (title, detail, bool(error))
        self._draw_screen_notice()

    def _clear_screen_notice(self):
        self._screen_notice = None
        self._draw_screen_notice()

    def _draw_screen_notice(self):
        canvas = getattr(self, "canvas", None)
        if canvas is None:
            return
        try:
            canvas.delete("screen_notice")
        except Exception:
            return
        notice = getattr(self, "_screen_notice", None)
        scale = getattr(self, "_scale", None)
        if not notice or not scale:
            return
        title, detail, error = notice
        try:
            sx, sy = self._px(self.screen_rect[0], self.screen_rect[1])
            sw = max(1.0, self.screen_rect[2] * scale)
            sh = max(1.0, self.screen_rect[3] * scale)
            canvas.create_rectangle(sx, sy, sx + sw, sy + sh, fill="#101116", outline="",
                                    tags=("screen_notice",))
            cx, cy = sx + sw / 2.0, sy + sh / 2.0
            wrap = max(60, int(sw * 0.86))
            tsize = max(10, int(round(min(sw, sh) * 0.085)))
            dsize = max(8, int(round(min(sw, sh) * 0.048)))
            title_fill = ERR if error else FG
            if detail:
                canvas.create_text(cx, cy - dsize * 1.3, text=title, fill=title_fill,
                                   font=("Segoe UI", tsize, "bold"), width=wrap, justify="center",
                                   anchor="center", tags=("screen_notice",))
                canvas.create_text(cx, cy + dsize * 2.3, text=detail, fill="#ffd0d0" if error else DIM,
                                   font=("Segoe UI", dsize), width=wrap, justify="center",
                                   anchor="center", tags=("screen_notice",))
            else:
                canvas.create_text(cx, cy, text=title, fill=title_fill,
                                   font=("Segoe UI", tsize, "bold"), width=wrap, justify="center",
                                   anchor="center", tags=("screen_notice",))
            canvas.tag_raise("screen_notice")
        except Exception:
            pass

    def set_screen_fast(self, enabled):
        if getattr(self, "rs", None) is not None:
            self.set_status("Fast screen applies to the add-in stream only (Remote Screen is active)")
            return
        enabled = bool(enabled)
        if enabled == getattr(self, "screen_fast", False):
            return
        self.screen_fast = enabled
        c = load_config()
        c["screen_fast"] = enabled
        save_config(c)
        self._screen_gen = getattr(self, "_screen_gen", 0) + 1
        self._set_screen_notice("Switching screen stream...", "", error=False)
        self._close_screen_stream()
        self._sync_big_screen_button()
        self.set_status("Live screen: %s" % ("fast 640x400" if enabled else "full 1280x800"))

    def _screen_loop(self):
        opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
        reported = False
        while not self._closing:
            port = self.conn.local_port
            if not port:
                time.sleep(0.3)
                continue
            gen = getattr(self, "_screen_gen", 0)
            half, fps = self._screen_stream_params()
            host = self.conn.host if getattr(self.conn, "direct", False) else "127.0.0.1"
            url = "http://%s:%d/stream?half=%d&fps=%d" % (host, port, half, fps)
            resp = None
            try:
                # No read timeout: /stream intentionally sends nothing while the screen is unchanged.
                resp = opener.open(url, timeout=None)
                self._screen_resp = resp
                if gen != getattr(self, "_screen_gen", 0):
                    raise EOFError("screen mode changed")
                reported = False
                with resp:
                    while not self._closing:
                        line = resp.readline()
                        if not line:
                            raise EOFError("screen stream closed")
                        if gen != getattr(self, "_screen_gen", 0):
                            raise EOFError("screen mode changed")
                        if not line.lower().startswith(b"content-length:"):
                            continue
                        try:
                            length = int(line.split(b":", 1)[1].strip())
                        except Exception:
                            continue
                        while True:
                            l2 = resp.readline()
                            if not l2:
                                raise EOFError("screen stream ended")
                            if l2.lower().startswith(b"content-length:"):
                                try:
                                    length = int(l2.split(b":", 1)[1].strip())
                                except Exception:
                                    pass
                            if l2 in (b"\r\n", b"\n"):
                                break
                        data = resp.read(length)
                        if len(data) != length:
                            raise EOFError("short screen frame")
                        if gen != getattr(self, "_screen_gen", 0):
                            raise EOFError("screen mode changed")
                        self._accept_screen_frame(data)
            except Exception as e:
                if self._closing:
                    break
                if gen != getattr(self, "_screen_gen", 0):
                    if resp is not None:
                        try:
                            resp.close()
                        except Exception:
                            pass
                    if self._screen_resp is resp:
                        self._screen_resp = None
                    continue
                if not reported:
                    reported = True
                    title, detail = screen_stream_error_notice(e)
                    self.post(lambda e=e: self.set_status("Screen stream: %s (retrying)" % e, error=True))
                    self.post(lambda title=title, detail=detail: self._set_screen_notice(
                        title, detail, error=True))
                time.sleep(1.0)
            finally:
                if resp is not None and self._screen_resp is resp:
                    self._screen_resp = None

    def _accept_screen_frame(self, data):
        if not data.startswith(b"\x89PNG\r\n\x1a\n") or len(data) < 24:
            return
        try:
            w, h = struct.unpack(">II", data[16:24])
        except Exception:
            return
        if (w, h) not in ((1280, 800), (640, 400)):
            return
        self._latest_frame_data = data
        with self._obs_cond:
            self._obs_seq += 1
            self._obs_png = data
            self._obs_cond.notify_all()
        self.post(self._apply_latest_frame)

    def _obs_wait(self, last_seq, timeout=1.0):
        """Wait for a newer screen frame for an OBS stream client; returns (seq, png or None)."""
        with self._obs_cond:
            if self._obs_seq == last_seq and not self._closing:
                self._obs_cond.wait(timeout)
            if self._closing:
                return last_seq, None
            return self._obs_seq, self._obs_png

    def _obs_controller_jpeg(self):
        """Capture the whole app window (panel + live screen + any trail) as JPEG for OBS."""
        if not HAVE_PIL or os.name != "nt":
            return None
        with self._obs_capture_lock:
            try:
                if not self._top_hwnd:
                    h = self.root.winfo_id()
                    parent = ctypes.windll.user32.GetParent(h)
                    self._top_hwnd = parent or h
                im = capture_window_client(self._top_hwnd)
                if im is None or im.width < 10 or im.height < 10:
                    return None
                buf = io.BytesIO()
                im.save(buf, "JPEG", quality=84)
                return buf.getvalue()
            except Exception:
                return None

    def _apply_latest_frame(self):
        if self._closing:
            return
        data = getattr(self, "_latest_frame_data", None)
        if data is None:
            return
        if not HAVE_PIL:
            try:
                self._screen_photo = tk.PhotoImage(data=base64.b64encode(data).decode("ascii"))
                self._clear_screen_notice()
                self._update_screen_item()
            except Exception as e:
                self.set_status("Screen frame error: %s" % e, error=True)
                self._set_screen_notice("Screen frame error", str(e), error=True)
            return
        try:
            im = Image.open(io.BytesIO(data))
            im.load()
            if im.mode != "RGBA":
                im = im.convert("RGBA")
            self._last_frame_pil = im
            self._last_frame_png = data
            self._clear_screen_notice()
            if im.size == (1280, 800) and getattr(self, "model", "one") == "one":
                bank = self._detect_qlink_bank(im)
                if bank:
                    self._set_qlink_bank(bank)
            self._update_screen_photo()
            self._update_big_screen(im)
        except Exception as e:
            self.set_status("Screen frame error: %s" % e, error=True)
            self._set_screen_notice("Screen frame error", str(e), error=True)

    def _update_screen_item(self):
        if not self._scale or self._screen_photo is None:
            return
        sx, sy = self._px(self.screen_rect[0], self.screen_rect[1])
        if self._screen_item is None:
            self._screen_item = self.canvas.create_image(sx, sy, anchor="nw", image=self._screen_photo,
                                                         tags=("screen",))
        else:
            self.canvas.itemconfigure(self._screen_item, image=self._screen_photo)
            self.canvas.coords(self._screen_item, sx, sy)
        # keep screen above panel background but below dynamic outlines and click trail
        try:
            self.canvas.tag_raise("screen")
            self.canvas.tag_raise("trail")
            self.canvas.tag_raise("screen_notice")
            self.canvas.tag_raise("screen_notice")
        except Exception:
            pass

    def _update_screen_photo(self):
        if not HAVE_PIL or not self._scale:
            return
        if self._last_frame_pil is None:
            return
        w = max(1, int(round(self.screen_rect[2] * self._scale)))
        h = max(1, int(round(self.screen_rect[3] * self._scale)))
        im = self._last_frame_pil
        small = im.resize((w, h), _LANCZOS) if im.size != (w, h) else im
        self._screen_photo = ImageTk.PhotoImage(small)
        self._update_screen_item()

    def _update_big_screen(self, im):
        if self.big_label is None:
            return
        try:
            if not self.big_label.winfo_exists():
                self.big_label = None
                return
            self.big_photo = ImageTk.PhotoImage(im)
            self.big_label.configure(image=self.big_photo, text="")
        except Exception:
            self.big_label = None

    def _detect_qlink_bank(self, im):
        """Detect the active Q-Link bank from the orange (#ff7f00) bounds highlight on the plugin page."""
        if im.size != (1280, 800):
            return None
        try:
            px = im.load()
        except Exception:
            return None

        def orange(x, y):
            if x < 0 or x >= 1280 or y < 0 or y >= 800:
                return False
            r, g, b = px[x, y][:3]
            return r >= 246 and 116 <= g <= 138 and b <= 24

        def h_edge(xa, xb, y, inward):
            total = hits = 0
            for x in range(xa, xb, 2):
                total += 1
                for d in range(4):
                    if orange(x, y + inward * d):
                        hits += 1
                        break
            return (hits / total) if total else 0.0

        def v_edge(ya, yb, x, inward):
            total = hits = 0
            for y in range(ya, yb, 2):
                total += 1
                for d in range(4):
                    if orange(x + inward * d, y):
                        hits += 1
                        break
            return (hits / total) if total else 0.0

        best, best_score = None, 0.0
        for idx, (x, y, w, h) in enumerate(QLINK_BOUNDS):
            x0, y0, x1, y1 = x, y, x + w - 1, y + h - 1
            # Straight part of each edge, avoiding rounded corners.
            inset = 14
            ratios = [
                h_edge(x0 + inset, x1 - inset, y0, +1),
                h_edge(x0 + inset, x1 - inset, y1, -1),
                v_edge(y0 + inset, y1 - inset, x0, +1),
                v_edge(y0 + inset, y1 - inset, x1, -1),
            ]
            score = min(ratios)
            if score >= 0.30 and sum(ratios) > best_score:
                best, best_score = idx, sum(ratios)
        if best is not None:
            return best + 1
        return None

    # ------------------------------------------------------- touch helpers
    def _touch_down(self, x, y):
        if self._macro_recording is not None:
            self._macro_record_step({"type": "touch_down", "x": int(x), "y": int(y)})
        self._screen_touch_down = True
        self._screen_last_xy = (x, y)
        self._screen_last_t = time.monotonic()
        self.submit(lambda x=x, y=y: self.conn.touch_down(x, y),
                    lambda r, err: None if err is None else self.set_status("Screen touch failed: %s" % err, error=True))

    def _touch_move(self, x, y):
        if not self._screen_touch_down:
            return
        now = time.monotonic()
        lx, ly = self._screen_last_xy
        if (abs(x - lx) >= 2 or abs(y - ly) >= 2) and now - self._screen_last_t >= 0.03:
            self._screen_last_xy = (x, y)
            self._screen_last_t = now
            if self._macro_recording is not None:
                self._macro_record_step({"type": "touch_move", "x": int(x), "y": int(y)})
            self.submit(lambda x=x, y=y: self.conn.touch_move(x, y))

    def _touch_up(self):
        if not self._screen_touch_down:
            return
        self._screen_touch_down = False
        if self._macro_recording is not None:
            self._macro_record_step({"type": "touch_up"})
        self.submit(lambda: self.conn.touch_up())

    def _widget_xy(self, widget, event):
        w = max(1, widget.winfo_width())
        h = max(1, widget.winfo_height())
        x = max(0, min(1279, int(round(event.x * 1280.0 / w))))
        y = max(0, min(799, int(round(event.y * 800.0 / h))))
        return x, y

    def _big_down(self, event):
        x, y = self._widget_xy(event.widget, event)
        self._touch_down(x, y)

    def _big_move(self, event):
        x, y = self._widget_xy(event.widget, event)
        self._touch_move(x, y)

    def _big_up(self, event):
        self._touch_up()

    # ------------------------------------------------------- canvas input
    def _canvas_base_xy(self, event):
        if not self._scale:
            return None
        return ((event.x - self._ox) / self._scale, (event.y - self._oy) / self._scale)

    def _hit_test(self, bx, by):
        sx, sy, sw, sh = self.screen_rect
        if sx <= bx <= sx + sw and sy <= by <= sy + sh:
            return ("screen", None)
        for i, (cx, cy) in enumerate(self.knob_centers):
            if (bx - cx) ** 2 + (by - cy) ** 2 <= self.knob_hit_r ** 2:
                return ("knob", i)
        ts = (getattr(self, "device_layout", None) or {}).get("touch_strip")
        if ts and "TOUCH-STRIP" in getattr(self, "available", ()):
            tx, ty, tw, th = ts["rect"]
            if tx <= bx <= tx + tw and ty <= by <= ty + th:
                return ("strip", None)
        cf = (getattr(self, "device_layout", None) or {}).get("crossfader")
        if cf:
            tx, ty, tw, th = cf["rect"]
            ch = cf["cap"][3]
            if tx - 6 <= bx <= tx + tw + 6 and ty + th / 2 - ch / 2 <= by <= ty + th / 2 + ch / 2:
                return ("fader", None)
        dx, dy = self.dial_center
        if (bx - dx) ** 2 + (by - dy) ** 2 <= self.dial_hit_r ** 2:
            return ("dial", None)
        for p in self.pads:
            x, y, w, h = p["rect"]
            if x <= bx <= x + w and y <= by <= y + h:
                return ("pad", p)
        for b in self.button_defs:
            x, y, w, h = b["x"], b["y"], b["w"], b["h"]
            if x <= bx <= x + w and y <= by <= y + h:
                return ("button", b)
        return None

    def _schedule_delete(self, items, ms):
        def gone():
            for it in items:
                self._safe_delete(it)
        try:
            self.root.after(ms, gone)
        except Exception:
            pass

    def _flash_rect(self, rect):
        """Layered, vivid press cue: translucent orange wash + bright orange halo + white inner edge."""
        if not self._scale:
            return
        x, y, w, h = rect
        sc = self._scale
        x0, y0 = self._px(x - 1, y - 1)
        x1, y1 = self._px(x + w + 1, y + h + 1)
        items = []
        try:
            items.append(self.canvas.create_rectangle(
                x0, y0, x1, y1, fill="#ff8a00", outline="", stipple="gray25", tags=("press",)))
            items.append(self.canvas.create_rectangle(
                x0 - 2, y0 - 2, x1 + 2, y1 + 2, outline="#ff8a00",
                width=max(4, int(round(5.0 * sc))), tags=("press",)))
            items.append(self.canvas.create_rectangle(
                x0, y0, x1, y1, outline="#fff4d6",
                width=max(2, int(round(2.2 * sc))), tags=("press",)))
            self.canvas.tag_raise("press")
            self.canvas.tag_raise("trail")
            self.canvas.tag_raise("screen_notice")
        except Exception:
            pass
        self._schedule_delete(items, 150)

    def _flash_circle(self, center, radius, inner=0.0):
        """Layered press cue for a knob / dial."""
        if not self._scale:
            return
        cx, cy = self._px(center[0], center[1])
        r = radius * self._scale
        items = []
        try:
            items.append(self.canvas.create_oval(
                cx - r - 4, cy - r - 4, cx + r + 4, cy + r + 4, outline="#ff8a00",
                width=max(4, int(round(5.0 * self._scale))), tags=("press",)))
            items.append(self.canvas.create_oval(
                cx - r, cy - r, cx + r, cy + r, outline="#fff4d6",
                width=max(2, int(round(2.2 * self._scale))), tags=("press",)))
            self.canvas.tag_raise("press")
            self.canvas.tag_raise("trail")
            self.canvas.tag_raise("screen_notice")
        except Exception:
            pass
        self._schedule_delete(items, 150)

    def _safe_delete(self, item):
        try:
            self.canvas.delete(item)
        except Exception:
            pass

    def _trail_sync_delay_ms(self):
        """Delay trail marks to match the current desktop audio output latency."""
        if not getattr(self, "trail_sync", True):
            return 0.0
        if not getattr(self, "desktop_audio_enabled", True):
            return 0.0
        player = getattr(self, "audio_player", None)
        if player is None:
            return 0.0
        try:
            st = player.status()
            if not (st.get("enabled") and st.get("playing") and not st.get("error")):
                return 0.0
            return max(0.0, min(220.0, float(player.latency_ms())))
        except Exception:
            return 0.0

    def _add_trail(self, x, y, kind):
        """Queue an inward-collapsing click/touch cue, aligned to audio when enabled."""
        if not self.trail_enabled:
            return
        if kind == "screen":
            if not self.trail_screen:
                return
            color = self.trail_colors["screen"]
        elif kind == "hardware":
            if not self.trail_hardware:
                return
            color = self.trail_colors["hardware"]
        else:
            if not self.trail_controls:
                return
            color = self.trail_colors["controls"]
        now = time.monotonic()
        if self._trail_last:
            lt, lx, ly, lk = self._trail_last
            if lk == kind and now - lt < 0.04 and abs(x - lx) < 3 and abs(y - ly) < 3:
                return
        self._trail_last = (now, x, y, kind)
        delay_ms = self._trail_sync_delay_ms()
        if delay_ms >= 12.0:
            try:
                self.root.after(int(round(delay_ms)), lambda: self._spawn_trail(x, y, color))
                return
            except Exception:
                pass
        self._spawn_trail(x, y, color)

    def _spawn_trail(self, x, y, color):
        if getattr(self, "_closing", False) or not self.trail_enabled:
            return
        self._trail_seq += 1
        tag = "trail%d" % self._trail_seq
        now = time.monotonic()
        try:
            scale = max(0.8, min(1.8, self._scale or 1.0))
            r0 = 26.0 * scale
            rd0 = max(3.0, 4.2 * scale)
            w0 = max(2.0, 3.0 * scale)
            ring = self.canvas.create_oval(x - r0, y - r0, x + r0, y + r0,
                                           outline=color, width=int(round(w0)),
                                           tags=("trail", tag))
            dot = self.canvas.create_oval(x - rd0, y - rd0, x + rd0, y + rd0,
                                          fill=color, outline="",
                                          tags=("trail", tag))
            self.canvas.tag_raise("trail")
            self.canvas.tag_raise("screen_notice")
            self._trail_anims.append({"ring": ring, "dot": dot, "x": x, "y": y,
                                      "r0": r0, "rd0": rd0, "w0": w0, "tag": tag,
                                      "t0": now, "dur": 0.60})
            if self._trail_tick_job is None and not self._closing:
                self._trail_tick_job = self.root.after(16, self._trail_tick)
        except Exception:
            pass

    def _trail_tick(self):
        """Animate active trail cues: collapse big -> small, then remove."""
        self._trail_tick_job = None
        now = time.monotonic()
        keep = []
        for a in getattr(self, "_trail_anims", []):
            t = (now - a["t0"]) / a["dur"]
            if t >= 1.0:
                try:
                    self.canvas.delete(a["tag"])
                except Exception:
                    pass
                continue
            t = max(0.0, t)
            ease = 1.0 - t
            r = max(1.0, a["r0"] * (ease ** 1.25))
            rd = a["rd0"] * (ease ** 1.6)
            w = max(1.0, a["w0"] * (0.35 + 0.65 * ease))
            try:
                x, y = a["x"], a["y"]
                self.canvas.coords(a["ring"], x - r, y - r, x + r, y + r)
                self.canvas.itemconfigure(a["ring"], width=max(1, int(round(w))))
                if rd >= 0.6:
                    self.canvas.coords(a["dot"], x - rd, y - rd, x + rd, y + rd)
                    self.canvas.itemconfigure(a["dot"], state="normal")
                else:
                    self.canvas.itemconfigure(a["dot"], state="hidden")
                keep.append(a)
            except Exception:
                pass
        self._trail_anims = keep
        if keep and not self._closing:
            try:
                self._trail_tick_job = self.root.after(16, self._trail_tick)
            except Exception:
                self._trail_tick_job = None

    def _canvas_press(self, event):
        bxby = self._canvas_base_xy(event)
        if not bxby:
            return
        bx, by = bxby
        hit = self._hit_test(bx, by)
        if not hit:
            return
        kind, data = hit
        self._add_trail(event.x, event.y, "screen" if kind == "screen" else "control")
        if kind == "screen":
            sx, sy, sw, sh = self.screen_rect
            x = int(round((bx - sx) / sw * 1280.0))
            y = int(round((by - sy) / sh * 800.0))
            self._drag = "screen"
            self._touch_down(max(0, min(1279, x)), max(0, min(799, y)))
            self.set_status("Touch")
        elif kind == "knob":
            i = data
            self._drag = "knob"
            self._knob_drag = {"i": i, "last_y": by, "accum": 0.0}
            self._flash_circle(self.knob_centers[i], self.knob_r)
            self.qlink_down(i)
            self.set_status("Q-Link %d (%s)" % (i + 1, self.knob_names[i]))
        elif kind == "fader":
            self._drag = "fader"
            self._fader_to(bx)
        elif kind == "strip":
            self._drag = "strip"
            if "TOUCH-STRIP-PRESS" in self.available:
                self.submit(lambda: self.conn.button("TOUCH-STRIP-PRESS", action="down"))
            self._strip_to(by)
        elif kind == "dial":
            self._drag = "dial"
            self._dial_drag = {"last_y": by, "accum": 0.0, "moved": 0}
            self._flash_circle(self.dial_center, self.dial_r)
            self.set_status("Data dial")
        elif kind == "pad":
            name = data["name"]
            self._drag = "pad"
            self._flash_rect(data["rect"])
            self.tap_button(name, hold=60)
            self.set_status("Pad %d" % data["num"])
        else:
            b = data
            self._drag = "button"
            self._flash_rect((b["x"], b["y"], b["w"], b["h"]))
            if b["latch_default"]:
                self.toggle_latch(b["name"])
            else:
                self.tap_button(b["name"])
            if not b["latch_default"]:
                self.set_status("Button: %s" % b["name"])

    def _canvas_drag(self, event):
        bxby = self._canvas_base_xy(event)
        if not bxby or not self._drag:
            return
        bx, by = bxby
        self._add_trail(event.x, event.y, "screen" if self._drag == "screen" else "control")
        if self._drag == "screen":
            sx, sy, sw, sh = self.screen_rect
            x = int(round((bx - sx) / sw * 1280.0))
            y = int(round((by - sy) / sh * 800.0))
            self._touch_move(max(0, min(1279, x)), max(0, min(799, y)))
        elif self._drag == "knob" and self._knob_drag:
            d = self._knob_drag
            dy = d["last_y"] - by
            d["last_y"] = by
            d["accum"] += dy
            steps = int(d["accum"] / 6.0)
            if steps:
                d["accum"] -= steps * 6.0
                i = d["i"]
                self._knob_angles[i] = (self._knob_angles[i] + steps * 5.0) % 360.0
                self._update_knob_pointer(i)
                self.set_status("Q-Link %d: %s%d  (hold and drag up/down)" % (
                    i + 1, "+" if steps > 0 else "", steps))
                self.qlink_turn(i, steps)
        elif self._drag == "fader":
            self._fader_to(bx)
        elif self._drag == "strip":
            self._strip_to(by)
        elif self._drag == "dial" and self._dial_drag:
            d = self._dial_drag
            dy = d["last_y"] - by
            d["last_y"] = by
            d["accum"] += dy
            steps = int(d["accum"] / 8.0)
            if steps:
                d["accum"] -= steps * 8.0
                d["moved"] += abs(steps)
                self._dial_angle = (self._dial_angle + steps * 12.0) % 360.0
                self._update_dial_pointer()
                self.set_status("Data dial: %s%d" % ("+" if steps > 0 else "", steps))
                self.do_dial(steps)

    def _canvas_release(self, event):
        drag = self._drag
        self._drag = None
        if drag == "screen":
            self._touch_up()
        elif drag == "strip":
            self.canvas.delete("strip")
            if "TOUCH-STRIP-PRESS" in self.available:
                self.submit(lambda: self.conn.button("TOUCH-STRIP-PRESS", action="up"))
        elif drag == "knob" and self._knob_drag:
            i = self._knob_drag["i"]
            self._knob_drag = None
            self.qlink_up(i)
        elif drag == "dial" and self._dial_drag:
            d = self._dial_drag
            self._dial_drag = None
            if d["moved"] == 0 and "CURSOR-CENTRE" in self.available:
                self.tap_button("CURSOR-CENTRE", hold=100)

    def _canvas_right(self, event):
        bxby = self._canvas_base_xy(event)
        if not bxby:
            return
        bx, by = bxby
        hit = self._hit_test(bx, by)
        if not hit:
            return
        kind, data = hit
        if kind == "screen":
            self.open_big_screen()
        elif kind in ("button", "pad"):
            name = data["name"] if kind == "pad" else data["name"]
            self.toggle_latch(name, None)

    def _canvas_hover(self, event):
        if self._drag:
            return
        try:
            bxby = self._canvas_base_xy(event)
            if not bxby:
                return
            hit = self._hit_test(*bxby)
            self.canvas.configure(cursor="hand2" if hit else "")
        except Exception:
            pass

    # ------------------------------------------------------------- status
    def set_status(self, text, error=False):
        self.status_var.set(text)
        try:
            self.status_label.configure(fg=ERR if error else DIM)
        except Exception:
            pass

    def post(self, fn):
        self.ui_calls.put(fn)

    def _poll_ui(self):
        while True:
            try:
                fn = self.ui_calls.get_nowait()
            except queue.Empty:
                break
            try:
                fn()
            except Exception as e:
                self.set_status("UI error: %s" % e, error=True)
        up = self.conn.alive()
        if up != getattr(self, "_link_up", None):
            self._link_up = up
            try:
                self.link_label.configure(fg=GREEN if up else ERR)
            except Exception:
                pass
        now = time.monotonic()
        if now >= self._audio_badge_next:
            self._audio_badge_next = now + 1.0
            self._update_audio_badge()
        if not self._closing:
            self.root.after(16, self._poll_ui)

    # --------------------------------------------------------- fullscreen
    def toggle_fullscreen(self):
        self._fullscreen = not self._fullscreen
        try:
            self.root.attributes("-fullscreen", self._fullscreen)
        except Exception:
            pass
        if self._fullscreen:
            self.set_status("Fullscreen — press F11 or Esc to exit")

    def _escape(self, event=None):
        if self._fullscreen:
            self.toggle_fullscreen()
            return "break"
        try:
            fw = self.root.focus_get()
            if fw is not None and fw.winfo_toplevel() is not self.root:
                return "break"
        except Exception:
            pass
        if getattr(self, "_popups", None):
            return "break"
        self.on_close()
        return "break"

    # ---------------------------------------------------------- actions
    def submit(self, fn, done=None):
        self.worker.submit(fn, done)

    def tap_button(self, name, hold=60):
        if name not in self.available:
            self.set_status("%s is not in the MPC profile" % name, error=True)
            return
        if self._macro_recording is not None:
            self._macro_record_step({"type": "button", "name": name, "hold": int(hold)})
        self._mark_local_action(name)
        if name == "QLINK-BANK":
            self._set_qlink_bank(self.qlink_bank % 4 + 1)
        self.submit(lambda n=name, h=hold: self.conn.button(n, hold=h),
                    lambda r, err: None if err is None else self.set_status("%s failed: %s" % (name, err), error=True))

    def toggle_latch(self, name, widget=None):
        self._mark_local_action(name)
        if name in self.latched:
            if self._macro_recording is not None:
                self._macro_record_step({"type": "button_up", "name": name})
            self.latched.pop(name, None)
            if widget is not None:
                try:
                    if hasattr(widget, "set_latched"):
                        widget.set_latched(False)
                    else:
                        widget.configure(bg="#333333")
                except Exception:
                    pass
            self.submit(lambda n=name: self.conn.button(n, action="up"),
                        lambda r, err: None if err is None else self.set_status("Release %s failed: %s" % (name, err), error=True))
            self.set_status("Released %s" % name)
        else:
            if name not in self.available:
                self.set_status("%s is not in the MPC profile" % name, error=True)
                return
            if self._macro_recording is not None:
                self._macro_record_step({"type": "button_down", "name": name})
            self.latched[name] = widget
            if widget is not None:
                try:
                    if hasattr(widget, "set_latched"):
                        widget.set_latched(True)
                    else:
                        widget.configure(bg=ACCENT)
                except Exception:
                    pass
            self.submit(lambda n=name: self.conn.button(n, action="down"),
                        lambda r, err: None if err is None else self.set_status("Hold %s failed: %s" % (name, err), error=True))
            self.set_status("Holding %s (right-click or click again to release)" % name)
        self._refresh_latched_outlines()

    def _keepalive(self):
        if self._closing:
            return
        for name in list(self.latched):
            self.submit(lambda n=name: self.conn.button(n, action="down"))
        for idx in list(self._qlink_active):
            self.qlink_op(("down", idx))
        if getattr(self.conn, "direct", False) and getattr(self.conn, "local_port", None):
            threading.Thread(target=self.conn.probe, daemon=True).start()
        self.root.after(2000, self._keepalive)

    # ---------------------------------------------------------- Q-Links
    def qlink_op(self, op):
        with self._ql_cond:
            self._ql_ops.append(op)
            self._ql_cond.notify()

    def qlink_down(self, idx):
        self._mark_local_action(KNOB_NAMES[idx], TOUCH_NAMES[idx])
        self._qlink_active.add(idx)
        self.qlink_op(("down", idx))

    def qlink_turn(self, idx, delta):
        if not delta:
            return
        if self._macro_recording is not None:
            self._macro_record_step({"type": "turn", "name": KNOB_NAMES[idx],
                                     "steps": int(delta)})
        self._mark_local_action(KNOB_NAMES[idx], TOUCH_NAMES[idx])
        self.qlink_op(("turn", idx, int(delta)))

    def qlink_up(self, idx):
        self._mark_local_action(KNOB_NAMES[idx], TOUCH_NAMES[idx])
        self._qlink_active.discard(idx)
        self.qlink_op(("up", idx))

    def _qlink_worker(self):
        while not self._closing:
            with self._ql_cond:
                while not self._ql_ops and not self._closing:
                    self._ql_cond.wait(0.5)
                if self._closing:
                    return
                op = self._ql_ops.popleft()
                if op[0] == "turn":
                    idx, total = op[1], op[2]
                    while self._ql_ops and self._ql_ops[0][0] == "turn" and self._ql_ops[0][1] == idx:
                        total += self._ql_ops.popleft()[2]
                    op = ("turn", idx, total)
            try:
                kind = op[0]
                if kind == "down":
                    idx = op[1]
                    self.conn.button(self.touch_names[idx], action="down")
                    self._ql_sent_touch.add(idx)
                elif kind == "turn":
                    idx, total = op[1], op[2]
                    touch = self.touch_names[idx]
                    if idx not in self._ql_sent_touch:
                        self.conn.button(touch, action="down")
                        self._ql_sent_touch.add(idx)
                    while total:
                        step = max(-64, min(64, total))
                        self.conn.turn(self.knob_names[idx], step)
                        total -= step
                elif kind == "up":
                    idx = op[1]
                    self.conn.button(self.touch_names[idx], action="up")
                    self._ql_sent_touch.discard(idx)
            except Exception as e:
                self.post(lambda e=e: self.set_status("Q-Link failed: %s" % e, error=True))

    def do_dial(self, delta):
        if not delta:
            return
        if self._macro_recording is not None:
            self._macro_record_step({"type": "dial", "delta": int(delta)})
        self._mark_local_action("DIAL", "CURSOR-CENTRE", "CURSOR-CENTRE-2")
        self.submit(lambda d=delta: self.conn.dial(d),
                    lambda r, err: None if err is None else self.set_status("Dial failed: %s" % err, error=True))

    # ------------------------------------------------------------ popups
    def _toplevel(self, key, title, geometry):
        w = self._popups.get(key)
        if w is not None:
            try:
                if w.winfo_exists():
                    w.deiconify()
                    w.lift()
                    w.focus_set()
                    return w, False
            except Exception:
                self._popups.pop(key, None)
        w = tk.Toplevel(self.root)
        w.title(title)
        try:
            w.iconbitmap(default=ICON_PATH)
        except Exception:
            pass
        w.configure(bg=BG)
        try:
            w.transient(self.root)
        except Exception:
            pass
        try:
            size = geometry.split("+", 1)[0]
            pw, ph = (int(v) for v in size.lower().split("x"))
            rx, ry = self.root.winfo_rootx(), self.root.winfo_rooty()
            rw, rh = self.root.winfo_width(), self.root.winfo_height()
            wl, wt, ww, wh = _work_area(self.root)
            pw = min(pw, ww - 16)
            ph = min(ph, wh - 50)
            x = max(wl + 8, min(wl + ww - pw - 8, rx + (rw - pw) // 2))
            y = max(wt + 8, min(wt + wh - ph - 42, ry + (rh - ph) // 2))
            w.geometry("%dx%d+%d+%d" % (pw, ph, x, y))
        except Exception:
            w.geometry(geometry)
        w.protocol("WM_DELETE_WINDOW", lambda k=key, ww=w: self._close_popup(k, ww))
        self._popups[key] = w
        try:
            w.after(20, w.focus_force)
        except Exception:
            pass
        return w, True

    def _close_popup(self, key, w):
        self._popups.pop(key, None)
        if key == "bigscreen":
            self.big_label = None
            self.big_photo = None
        try:
            w.destroy()
        except Exception:
            pass

    def _plain_button(self, parent, name, label=None):
        text = label or self.meta.get("buttons", {}).get(name, _pretty(name))
        b = tk.Button(parent, text=text, wraplength=150, justify=tk.CENTER, bg="#333333", fg="#ededed",
                      activebackground="#4b4b4b", activeforeground="#ffffff", relief=tk.FLAT,
                      font=("Segoe UI", 9), command=lambda n=name: self.tap_button(n))
        if name not in self.available:
            b.configure(state=tk.DISABLED, bg="#252525", fg="#666666")
        return b

    # ------------------------------------------------------------ macros
    def _macro_ui_call(self):
        cb = getattr(self, "_macro_ui_refresh", None)
        if cb is not None:
            try:
                cb()
            except Exception:
                pass

    def _macro_record_step(self, step):
        """Append one recorded action to the active macro (merging quick knob/dial turns)."""
        idx = self._macro_recording
        if idx is None or not (0 <= idx < len(self.macros)):
            return
        now = time.monotonic()
        delay = 0 if not self._macro_record_last_t else int(round((now - self._macro_record_last_t) * 1000))
        delay = max(0, min(10000, delay))
        m = self.macros[idx]
        steps = m.setdefault("steps", [])
        typ = step.get("type")
        prev = steps[-1] if steps else None
        merged = False
        if prev is not None and delay <= 200 and typ in ("turn", "dial") and prev.get("type") == typ:
            if typ == "turn" and prev.get("name") == step.get("name"):
                prev["steps"] = int(prev.get("steps", 0)) + int(step.get("steps", 0))
                merged = True
            elif typ == "dial":
                prev["delta"] = int(prev.get("delta", 0)) + int(step.get("delta", 0))
                merged = True
        if not merged:
            item = dict(step)
            item["delay"] = delay
            steps.append(item)
        if len(steps) > 2000:
            del steps[:len(steps) - 2000]
        self._macro_record_last_t = now
        self._macro_ui_call()

    def _macro_start_recording(self, idx=None):
        if self._macro_playing:
            self._macro_stop_playback()
        if idx is None:
            idx = self.macro_selected
        if not (0 <= idx < len(self.macros)):
            return
        self._macro_recording = idx
        self._macro_record_last_t = 0.0
        self.set_status("Recording macro '%s' - use the controls, then click Macros to stop" %
                        self.macros[idx].get("name", ""))
        self._macro_ui_call()

    def _macro_stop_recording(self, save=True):
        if self._macro_recording is None:
            return
        idx = self._macro_recording
        self._macro_recording = None
        self._macro_record_last_t = 0.0
        if save:
            save_macros(self.macros)
        if 0 <= idx < len(self.macros):
            name = self.macros[idx].get("name", "")
            n = len(self.macros[idx].get("steps", []))
            self.set_status("Macro '%s': %d step%s" % (name, n, "" if n == 1 else "s"))
        self._macro_ui_call()

    def _macro_stop_playback(self):
        stop = getattr(self, "_macro_play_stop", None)
        if stop is not None:
            stop.set()
            self.set_status("Stopping macro...")

    def _macro_play_selected(self, idx=None):
        if self._macro_recording is not None:
            self._macro_stop_recording(save=True)
        if self._macro_playing:
            return
        if idx is None:
            idx = self.macro_selected
        if not (0 <= idx < len(self.macros)):
            return
        macro = json.loads(json.dumps(self.macros[idx]))
        if not macro.get("steps"):
            self.set_status("Macro '%s' has no steps" % macro.get("name", ""))
            return
        stop = threading.Event()
        self._macro_play_stop = stop
        self._macro_playing = True
        self._macro_play_text = "Playing '%s'..." % macro.get("name", "")
        self.set_status("Playing macro: %s" % macro.get("name", ""))
        t = threading.Thread(target=self._macro_play_worker, args=(macro, stop), daemon=True)
        self._macro_play_thread = t
        self._macro_ui_call()
        t.start()

    def _macro_run_step(self, step):
        typ = step.get("type")
        if typ == "wait":
            return
        if typ == "button":
            name = str(step.get("name", ""))
            hold = max(1, min(10000, int(step.get("hold", 60) or 60)))
            self._mark_local_action(name)
            self.conn.button(name, hold=hold)
        elif typ == "button_down":
            name = str(step.get("name", ""))
            self._mark_local_action(name)
            self.conn.button(name, action="down")
        elif typ == "button_up":
            name = str(step.get("name", ""))
            self._mark_local_action(name)
            self.conn.button(name, action="up")
        elif typ == "turn":
            name = str(step.get("name", ""))
            steps = int(step.get("steps", 0) or 0)
            if not steps:
                return
            touch = name + "-TOUCH"
            has_touch = touch in getattr(self, "available", set())
            self._mark_local_action(name, touch if has_touch else "")
            if has_touch:
                self.conn.button(touch, action="down")
            try:
                remain = steps
                while remain:
                    chunk = max(-64, min(64, remain))
                    self.conn.turn(name, chunk)
                    remain -= chunk
            finally:
                if has_touch:
                    self.conn.button(touch, action="up")
        elif typ == "dial":
            remain = int(step.get("delta", 0) or 0)
            self._mark_local_action("DIAL", "CURSOR-CENTRE", "CURSOR-CENTRE-2")
            while remain:
                chunk = max(-63, min(63, remain))
                self.conn.dial(chunk)
                remain -= chunk
        elif typ == "touch_down":
            x = max(0, min(1279, int(step.get("x", 0) or 0)))
            y = max(0, min(799, int(step.get("y", 0) or 0)))
            self.conn.touch_down(x, y)
        elif typ == "touch_move":
            x = max(0, min(1279, int(step.get("x", 0) or 0)))
            y = max(0, min(799, int(step.get("y", 0) or 0)))
            self.conn.touch_move(x, y)
        elif typ == "touch_up":
            self.conn.touch_up()
        else:
            raise RuntimeError("Unknown macro step type: %r" % (typ,))

    def _macro_play_worker(self, macro, stop):
        name = macro.get("name", "")
        steps = macro.get("steps", [])
        loop = bool(macro.get("loop"))
        error = None
        try:
            while not stop.is_set():
                for i, step in enumerate(steps):
                    if stop.is_set():
                        break
                    try:
                        delay = max(0, min(60000, int(step.get("delay", 0) or 0))) / 1000.0
                    except Exception:
                        delay = 0.0
                    if delay and stop.wait(delay):
                        break
                    if stop.is_set():
                        break
                    self._macro_play_text = "Playing '%s' - step %d/%d" % (name, i + 1, len(steps))
                    self.post(self._macro_ui_call)
                    self._macro_run_step(step)
                if stop.is_set() or not loop:
                    break
                if stop.wait(0.05):
                    break
        except Exception as e:
            error = str(e)
        stopped = stop.is_set()
        self.post(lambda: self._macro_play_finished(name, error, stopped))

    def _macro_play_finished(self, name, error, stopped):
        self._macro_playing = False
        self._macro_play_stop = None
        self._macro_play_thread = None
        self._macro_play_text = ""
        if error:
            self.set_status("Macro '%s' failed: %s" % (name, error), error=True)
        elif stopped:
            self.set_status("Macro stopped: %s" % name)
        else:
            self.set_status("Macro finished: %s" % name)
        self._macro_ui_call()

    def _dialog_header(self, w, kicker, title, subtitle=None):
        head = tk.Frame(w, bg=BG)
        head.pack(fill=tk.X, padx=18, pady=(16, 12))
        tk.Label(head, text=kicker.upper(), bg=BG, fg=ACCENT,
                 font=("Segoe UI", 8, "bold")).pack(anchor="w")
        tk.Label(head, text=title, bg=BG, fg=FG,
                 font=("Segoe UI", 15, "bold")).pack(anchor="w", pady=(1, 0))
        if subtitle:
            tk.Label(head, text=subtitle, bg=BG, fg=DIM, justify=tk.LEFT,
                     font=("Segoe UI", 9)).pack(anchor="w", pady=(3, 0))
        return head

    def open_all_buttons(self):
        w, new = self._toplevel("all", "MPC buttons - full profile", "840x700")
        if not new:
            return
        self._dialog_header(w, "Hardware profile", "All MPC buttons",
                            "Every button in buttons.conf. Left-click sends a press; right-click holds/latches until released.")
        card, body = _ui_card(w, None, {"fill": "both", "expand": True, "padx": 18, "pady": (0, 16)})
        sf = ScrollFrame(body, bg=CARD_BG)
        sf.pack(fill=tk.BOTH, expand=True)
        grid = tk.Frame(sf.inner, bg=CARD_BG)
        grid.pack(fill=tk.X, padx=0, pady=0)
        cols = 3
        for c in range(cols):
            grid.grid_columnconfigure(c, weight=1, uniform="btn")
        for i, name in enumerate(self.buttons):
            b = RoundButton(grid, self.meta.get("buttons", {}).get(name, _pretty(name)),
                            lambda n=name: self.tap_button(n), bg=CARD_BG,
                            width=250, height=44, wrap=230, accent=(name in self.latched))
            if name not in self.available:
                b.set_enabled(False)
            b.grid(row=i // cols, column=i % cols, sticky="ew", padx=4, pady=3)
            b.bind("<Button-3>", lambda e, n=name, ww=b: self.toggle_latch(n, ww))
            b.bind("<MouseWheel>", lambda e, sf=sf: sf.canvas.yview_scroll(int(-e.delta / 120), "units"))
        sf.canvas.bind("<MouseWheel>", lambda e: sf.canvas.yview_scroll(int(-e.delta / 120), "units"), add="+")
        grid.bind("<MouseWheel>", lambda e: sf.canvas.yview_scroll(int(-e.delta / 120), "units"), add="+")

    def open_qlink_modes(self):
        w, new = self._toplevel("qlink", "MPC Q-Link modes", "740x390")
        if not new:
            return
        self._dialog_header(w, "Q-Link bank", "Q-Link modes",
                            "For the Baglama+ screen mapping the MPC project should be in Screen mode.\n"
                            "The 4 LEDs above the panel's Q-LINK button show the current Q-Link bank.")
        for group, names in (
            ("Modes", ["QLINK-MODE-SCREEN", "QLINK-MODE-PROGRAM", "QLINK-MODE-PROJECT",
                       "QLINK-MODE-PAD-SCENE", "QLINK-MODE-PAD-PARAM"]),
            ("Bank", ["QLINK-BANK"]),
        ):
            card, body = _ui_card(w, group, {"fill": "x", "padx": 18, "pady": (0, 10)})
            for c in range(3):
                body.grid_columnconfigure(c, weight=1, uniform="qbtn")
            for i, name in enumerate(names):
                text = self.meta.get("buttons", {}).get(name, _pretty(name))
                b = RoundButton(body, text, lambda n=name: self.tap_button(n), bg=CARD_BG,
                                width=215, height=34, wrap=195)
                if name not in self.available:
                    b.set_enabled(False)
                b.grid(row=i // 3, column=i % 3, sticky="ew", padx=4, pady=4)

    @staticmethod
    def _format_macro_step(step, idx):
        delay = int(step.get("delay", 0) or 0)
        pre = "%dms  " % delay if delay else ""
        typ = step.get("type", "?")
        if typ == "button":
            desc = "Button %s (%d ms)" % (step.get("name", "?"), int(step.get("hold", 60) or 60))
        elif typ == "button_down":
            desc = "Hold %s" % step.get("name", "?")
        elif typ == "button_up":
            desc = "Release %s" % step.get("name", "?")
        elif typ == "turn":
            desc = "Turn %s %+d" % (step.get("name", "?"), int(step.get("steps", 0) or 0))
        elif typ == "dial":
            desc = "Data dial %+d" % int(step.get("delta", 0) or 0)
        elif typ == "touch_down":
            desc = "Touch down (%d, %d)" % (int(step.get("x", 0) or 0), int(step.get("y", 0) or 0))
        elif typ == "touch_move":
            desc = "Touch move (%d, %d)" % (int(step.get("x", 0) or 0), int(step.get("y", 0) or 0))
        elif typ == "touch_up":
            desc = "Touch up"
        elif typ == "wait":
            desc = "Wait"
        else:
            desc = str(typ)
        return "%2d. %s%s" % (idx + 1, pre, desc)

    def open_macros(self):
        w, new = self._toplevel("macros", "Macros", "940x680")
        if not new:
            return
        if not self.macros:
            self.macros = [{"name": "Macro 1", "loop": False, "steps": []}]
            self.macro_selected = 0
            save_macros(self.macros)
        self.macro_selected = max(0, min(self.macro_selected, len(self.macros) - 1))
        self._dialog_header(w, "Automation", "Macros",
                            "Record a sequence of controls, play it back, and remove or edit steps.")

        body = tk.Frame(w, bg=BG)
        body.pack(fill=tk.BOTH, expand=True, padx=18, pady=(0, 14))
        left, lbody = _ui_card(body, "Macros", {"side": tk.LEFT, "fill": tk.Y, "padx": (0, 10)})
        left.configure(width=232)
        left.pack_propagate(False)
        lwrap = tk.Frame(lbody, bg=CARD_BG)
        lwrap.pack(fill=tk.BOTH, expand=True)
        macro_lb = tk.Listbox(lwrap, bg=FIELD_BG, fg=FG, selectbackground=ACCENT,
                              selectforeground="#ffffff", relief=tk.FLAT, font=("Segoe UI", 9),
                              highlightthickness=1, highlightbackground=FIELD_EDGE,
                              activestyle="none", exportselection=False)
        lvs = DarkScrollbar(lwrap, command=macro_lb.yview, width=14, bg=FIELD_BG)
        macro_lb.configure(yscrollcommand=lvs.set)
        macro_lb.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        lvs.pack(side=tk.RIGHT, fill=tk.Y, padx=(4, 0))
        lbtns = tk.Frame(lbody, bg=CARD_BG)
        lbtns.pack(fill=tk.X, pady=(8, 0))
        for c in range(3):
            lbtns.grid_columnconfigure(c, weight=1)

        right = tk.Frame(body, bg=BG)
        right.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        top, tbody = _ui_card(right, "Selected macro", {"fill": "x", "pady": (0, 10)})
        name_row = tk.Frame(tbody, bg=CARD_BG)
        name_row.pack(fill=tk.X)
        tk.Label(name_row, text="Name", bg=CARD_BG, fg=FG, font=("Segoe UI", 9)).pack(side=tk.LEFT)
        name_var = tk.StringVar()
        name_ent = _ui_entry(name_row, name_var, width=26, font=("Segoe UI", 10))
        name_ent.pack(side=tk.LEFT, fill=tk.X, expand=True, padx=(8, 0), ipady=4)

        ctl = tk.Frame(tbody, bg=CARD_BG)
        ctl.pack(fill=tk.X, pady=(8, 0))
        record_btn = RoundButton(ctl, "Record", None, primary=True, bg=CARD_BG, width=122, height=30)
        play_btn = RoundButton(ctl, "Play", None, accent=True, bg=CARD_BG, width=72, height=30)
        stop_btn = RoundButton(ctl, "Stop", None, bg=CARD_BG, width=64, height=30)
        close_btn = RoundButton(ctl, "Close", None, bg=CARD_BG, width=72, height=30)
        loop_var = tk.BooleanVar(value=False)
        record_btn.pack(side=tk.LEFT, padx=(0, 6))
        play_btn.pack(side=tk.LEFT, padx=(0, 6))
        stop_btn.pack(side=tk.LEFT, padx=(0, 6))
        RoundCheck(ctl, "Loop", loop_var, None, bg=CARD_BG).pack(side=tk.LEFT, padx=(4, 0))
        close_btn.pack(side=tk.RIGHT)

        macro_status_var = tk.StringVar()
        tk.Label(tbody, textvariable=macro_status_var, bg=CARD_BG, fg=DIM, justify=tk.LEFT,
                 wraplength=620, font=("Segoe UI", 8)).pack(anchor="w", pady=(6, 0))

        steps_card, sbody = _ui_card(right, "Steps", {"fill": "both", "expand": True})
        swrap = tk.Frame(sbody, bg=CARD_BG)
        swrap.pack(fill=tk.BOTH, expand=True)
        step_lb = tk.Listbox(swrap, bg=FIELD_BG, fg=FG, selectbackground=ACCENT,
                             selectforeground="#ffffff", relief=tk.FLAT, font=("Consolas", 9),
                             highlightthickness=1, highlightbackground=FIELD_EDGE,
                             activestyle="none", exportselection=False)
        svs = DarkScrollbar(swrap, command=step_lb.yview, width=14, bg=FIELD_BG)
        step_lb.configure(yscrollcommand=svs.set)
        step_lb.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        svs.pack(side=tk.RIGHT, fill=tk.Y, padx=(4, 0))
        sbtns = tk.Frame(sbody, bg=CARD_BG)
        sbtns.pack(fill=tk.X, pady=(8, 0))

        syncing = {"v": False}

        def current_macro():
            if 0 <= self.macro_selected < len(self.macros):
                return self.macros[self.macro_selected]
            return None

        def selected_step():
            cur = step_lb.curselection()
            return int(cur[0]) if cur else None

        def refresh_macro_list():
            syncing["v"] = True
            macro_lb.delete(0, tk.END)
            for i, m in enumerate(self.macros):
                prefix = "REC  " if self._macro_recording == i else ""
                macro_lb.insert(tk.END, prefix + m.get("name", "Macro"))
            if self.macros:
                idx = max(0, min(len(self.macros) - 1, self.macro_selected))
                macro_lb.selection_set(idx)
                macro_lb.see(idx)
            syncing["v"] = False

        def refresh_steps(select_idx=None, select_last=False):
            step_lb.delete(0, tk.END)
            m = current_macro()
            steps = m.get("steps", []) if m else []
            for i, st in enumerate(steps):
                step_lb.insert(tk.END, self._format_macro_step(st, i))
            if select_idx is not None and 0 <= select_idx < len(steps):
                step_lb.selection_set(select_idx)
                step_lb.see(select_idx)
            elif select_last and steps:
                step_lb.selection_set(len(steps) - 1)
                step_lb.see(len(steps) - 1)

        def update_controls():
            m = current_macro()
            n = len(m.get("steps", [])) if m else 0
            record_btn.set_text("Stop recording" if self._macro_recording is not None else "Record")
            record_btn.set_enabled(not self._macro_playing and bool(self.macros))
            play_btn.set_enabled(bool(m) and n > 0 and not self._macro_playing)
            stop_btn.set_enabled(self._macro_playing)
            if self._macro_recording is not None and 0 <= self._macro_recording < len(self.macros):
                rm = self.macros[self._macro_recording]
                text = "Recording '%s' - %d step(s). Use the controls, then click Stop recording." % (
                    rm.get("name", ""), len(rm.get("steps", [])))
            elif self._macro_playing:
                text = self._macro_play_text or "Playing..."
            elif m:
                text = "%d step(s), %s." % (n, "looping" if m.get("loop") else "play once")
            else:
                text = "No macro selected."
            macro_status_var.set(text)

        def load_selected():
            m = current_macro()
            syncing["v"] = True
            if m:
                name_var.set(m.get("name", ""))
                loop_var.set(bool(m.get("loop", False)))
            else:
                name_var.set("")
                loop_var.set(False)
            syncing["v"] = False
            refresh_macro_list()
            refresh_steps()
            update_controls()

        def ui_refresh():
            try:
                if not w.winfo_exists():
                    return
            except Exception:
                return
            refresh_macro_list()
            refresh_steps(select_last=(self._macro_recording is not None))
            update_controls()

        self._macro_ui_refresh = ui_refresh

        def on_select(event=None):
            if syncing["v"]:
                return
            cur = macro_lb.curselection()
            if not cur:
                return
            idx = int(cur[0])
            if idx == self.macro_selected:
                return
            if self._macro_recording is not None:
                self._macro_stop_recording(save=True)
            self.macro_selected = idx
            load_selected()

        def unique_name(base):
            names = {m.get("name", "") for m in self.macros}
            if base not in names:
                return base
            k = 2
            while "%s %d" % (base, k) in names:
                k += 1
            return "%s %d" % (base, k)

        def new_macro():
            if self._macro_recording is not None:
                self._macro_stop_recording(save=True)
            if self._macro_playing:
                self._macro_stop_playback()
            self.macros.append({"name": unique_name("Macro 1"), "loop": False, "steps": []})
            self.macro_selected = len(self.macros) - 1
            save_macros(self.macros)
            load_selected()
            name_ent.focus_set()

        def copy_macro():
            m = current_macro()
            if not m:
                return
            if self._macro_recording is not None:
                self._macro_stop_recording(save=True)
            if self._macro_playing:
                self._macro_stop_playback()
            self.macros.append({"name": unique_name(m.get("name", "Macro") + " copy"),
                                "loop": bool(m.get("loop")),
                                "steps": json.loads(json.dumps(m.get("steps", [])))})
            self.macro_selected = len(self.macros) - 1
            save_macros(self.macros)
            load_selected()

        def delete_macro():
            if not current_macro():
                return
            name = self.macros[self.macro_selected].get("name", "")
            if not messagebox.askyesno(APP_NAME, "Delete macro '%s'?" % name, parent=w):
                return
            if self._macro_recording is not None:
                self._macro_stop_recording(save=True)
            if self._macro_playing:
                self._macro_stop_playback()
            del self.macros[self.macro_selected]
            self.macro_selected = max(0, min(self.macro_selected, len(self.macros) - 1))
            save_macros(self.macros)
            refresh_macro_list()
            load_selected()

        def name_changed(event=None):
            if syncing["v"]:
                return
            m = current_macro()
            if not m:
                return
            nm = name_var.get().strip()
            if not nm:
                return
            m["name"] = nm
            save_macros(self.macros)
            idx = self.macro_selected
            if 0 <= idx < len(self.macros):
                syncing["v"] = True
                macro_lb.delete(idx)
                prefix = "REC  " if self._macro_recording == idx else ""
                macro_lb.insert(idx, prefix + nm)
                macro_lb.selection_set(idx)
                syncing["v"] = False
            update_controls()

        def loop_changed():
            if syncing["v"]:
                return
            m = current_macro()
            if not m:
                return
            m["loop"] = bool(loop_var.get())
            save_macros(self.macros)
            update_controls()

        def record_click():
            if self._macro_recording is not None:
                self._macro_stop_recording(save=True)
            else:
                if self._macro_playing:
                    self._macro_stop_playback()
                if not self.macros:
                    new_macro()
                self._macro_start_recording(self.macro_selected)
                try:
                    w.withdraw()
                except Exception:
                    pass
            update_controls()

        def play_click():
            if not current_macro():
                return
            if self._macro_recording is not None:
                self._macro_stop_recording(save=True)
            if not self._macro_playing:
                self._macro_play_selected(self.macro_selected)
            update_controls()

        def stop_click():
            if self._macro_recording is not None:
                self._macro_stop_recording(save=True)
            if self._macro_playing:
                self._macro_stop_playback()
            update_controls()

        def remove_steps():
            if self._macro_recording is not None:
                return
            m = current_macro()
            if not m:
                return
            cur = list(step_lb.curselection())
            if not cur:
                return
            steps = m.get("steps", [])
            for i in reversed(cur):
                if 0 <= i < len(steps):
                    del steps[i]
            save_macros(self.macros)
            refresh_steps()
            update_controls()

        def move_step(delta):
            if self._macro_recording is not None:
                return
            m = current_macro()
            if not m:
                return
            cur = step_lb.curselection()
            if len(cur) != 1:
                return
            i = int(cur[0])
            steps = m.get("steps", [])
            j = i + delta
            if not (0 <= j < len(steps)):
                return
            steps[i], steps[j] = steps[j], steps[i]
            save_macros(self.macros)
            refresh_steps(select_idx=j)
            update_controls()

        def add_wait():
            if self._macro_recording is not None:
                return
            m = current_macro()
            if not m:
                return
            steps = m.setdefault("steps", [])
            steps.append({"type": "wait", "delay": 500})
            save_macros(self.macros)
            refresh_steps(select_last=True)
            update_controls()

        def open_step_editor(step_index):
            if self._macro_recording is not None:
                return
            m = current_macro()
            if not m:
                return
            steps = m.get("steps", [])
            if not (0 <= step_index < len(steps)):
                return
            step = steps[step_index]
            typ = step.get("type", "")
            ed = tk.Toplevel(w)
            ed.title("Edit macro step")
            ed.configure(bg=BG)
            ed.resizable(False, False)
            try:
                ed.transient(w)
                ed.grab_set()
            except Exception:
                pass
            head = tk.Frame(ed, bg=BG)
            head.pack(fill=tk.X, padx=18, pady=(14, 8))
            tk.Label(head, text="STEP %d" % (step_index + 1), bg=BG, fg=ACCENT,
                     font=("Segoe UI", 8, "bold")).pack(anchor="w")
            tk.Label(head, text=self._format_macro_step(step, step_index), bg=BG, fg=FG,
                     font=("Segoe UI", 11, "bold")).pack(anchor="w", pady=(2, 0))
            card, ebody = _ui_card(ed, "Values", {"fill": "x", "padx": 18, "pady": (0, 10)})
            vars_ = {}
            entries = []

            def add_field(label, key, value):
                v = tk.StringVar(value=str(value))
                vars_[key] = v
                tk.Label(ebody, text=label, bg=CARD_BG, fg=DIM,
                         font=("Segoe UI", 8)).pack(anchor="w", pady=(4, 1))
                e = _ui_entry(ebody, v, width=24, font=("Segoe UI", 10))
                e.pack(fill=tk.X, ipady=4)
                entries.append(e)
                return e

            add_field("Delay before this step (ms)", "delay", step.get("delay", 0))
            if typ == "button":
                add_field("Button profile name", "name", step.get("name", ""))
                add_field("Hold time (ms)", "hold", step.get("hold", 60))
            elif typ in ("button_down", "button_up"):
                add_field("Button profile name", "name", step.get("name", ""))
            elif typ == "turn":
                add_field("Knob profile name", "name", step.get("name", "QLINK1"))
                add_field("Steps (positive or negative)", "steps", step.get("steps", 1))
            elif typ == "dial":
                add_field("Dial delta (positive or negative)", "delta", step.get("delta", 1))
            elif typ in ("touch_down", "touch_move"):
                add_field("Screen X (0-1279)", "x", step.get("x", 0))
                add_field("Screen Y (0-799)", "y", step.get("y", 0))
            if typ in ("button", "button_down", "button_up", "turn"):
                tk.Label(ebody, text="Names come from buttons.conf, e.g. PAD-1, ERASE, QLINK1.",
                         bg=CARD_BG, fg=MUTED, font=("Segoe UI", 8)).pack(anchor="w", pady=(4, 0))
            bf = tk.Frame(ed, bg=BG)
            bf.pack(fill=tk.X, padx=18, pady=(0, 14))

            def save_step():
                try:
                    delay = int(float(vars_["delay"].get().strip() or "0"))
                except Exception:
                    messagebox.showerror(APP_NAME, "Delay must be a whole number of milliseconds.", parent=ed)
                    return
                ns = dict(step)
                ns["delay"] = max(0, min(60000, delay))
                try:
                    if typ == "button":
                        ns["name"] = vars_["name"].get().strip()
                        ns["hold"] = max(1, min(10000, int(float(vars_["hold"].get().strip() or "60"))))
                        if not ns["name"]:
                            raise ValueError("button name")
                    elif typ in ("button_down", "button_up"):
                        ns["name"] = vars_["name"].get().strip()
                        if not ns["name"]:
                            raise ValueError("button name")
                    elif typ == "turn":
                        ns["name"] = vars_["name"].get().strip()
                        ns["steps"] = max(-10000, min(10000, int(float(vars_["steps"].get().strip() or "0"))))
                        if not ns["name"]:
                            raise ValueError("knob name")
                    elif typ == "dial":
                        ns["delta"] = max(-10000, min(10000, int(float(vars_["delta"].get().strip() or "0"))))
                    elif typ in ("touch_down", "touch_move"):
                        ns["x"] = max(0, min(1279, int(float(vars_["x"].get().strip() or "0"))))
                        ns["y"] = max(0, min(799, int(float(vars_["y"].get().strip() or "0"))))
                except Exception:
                    messagebox.showerror(APP_NAME, "Check the step values (numbers / profile name).", parent=ed)
                    return
                steps[step_index] = ns
                save_macros(self.macros)
                ed.destroy()
                refresh_steps(select_idx=step_index)
                update_controls()

            RoundButton(bf, "Save", save_step, primary=True, bg=BG, width=100, height=32).pack(side=tk.RIGHT)
            RoundButton(bf, "Cancel", ed.destroy, bg=BG, width=92, height=32).pack(side=tk.RIGHT, padx=(0, 8))
            ed.bind("<Return>", lambda e: save_step())

            def cancel_editor(event=None):
                ed.destroy()
                return "break"
            ed.bind("<Escape>", cancel_editor)
            try:
                ed.update_idletasks()
                ew, eh = max(360, ed.winfo_reqwidth()), ed.winfo_reqheight()
                ex = w.winfo_rootx() + max(0, (w.winfo_width() - ew) // 2)
                ey = w.winfo_rooty() + max(0, (w.winfo_height() - eh) // 3)
                ed.geometry("%dx%d+%d+%d" % (ew, eh, ex, ey))
            except Exception:
                pass
            if entries:
                entries[0].focus_set()

        def edit_selected():
            idx = selected_step()
            if idx is not None:
                open_step_editor(idx)

        def close_macros():
            try:
                if self._macro_recording is not None:
                    self._macro_stop_recording(save=True)
                if self._macro_playing:
                    self._macro_stop_playback()
            except Exception:
                pass
            self._macro_ui_refresh = None
            self._close_popup("macros", w)
            return "break"

        macro_lb.bind("<<ListboxSelect>>", on_select)
        step_lb.bind("<Double-Button-1>", lambda e: edit_selected())
        name_ent.bind("<KeyRelease>", name_changed)
        # Loop checkbox needs the real handler after creation
        try:
            for child in ctl.winfo_children():
                if isinstance(child, RoundCheck):
                    child.command = loop_changed
        except Exception:
            pass
        record_btn.command = record_click
        play_btn.command = play_click
        stop_btn.command = stop_click
        close_btn.command = close_macros

        new_btn = RoundButton(lbtns, "New", new_macro, bg=CARD_BG, width=62, height=26)
        copy_btn = RoundButton(lbtns, "Copy", copy_macro, bg=CARD_BG, width=62, height=26)
        del_btn = RoundButton(lbtns, "Delete", delete_macro, bg=CARD_BG, width=62, height=26)
        new_btn.grid(row=0, column=0, sticky="ew", padx=(0, 2))
        copy_btn.grid(row=0, column=1, sticky="ew", padx=2)
        del_btn.grid(row=0, column=2, sticky="ew", padx=(2, 0))
        rm_btn = RoundButton(sbtns, "Remove", remove_steps, bg=CARD_BG, height=28)
        up_btn = RoundButton(sbtns, "Up", lambda: move_step(-1), bg=CARD_BG, height=28)
        dn_btn = RoundButton(sbtns, "Down", lambda: move_step(1), bg=CARD_BG, height=28)
        ed_btn = RoundButton(sbtns, "Edit...", edit_selected, bg=CARD_BG, height=28)
        wt_btn = RoundButton(sbtns, "Add wait", add_wait, bg=CARD_BG, height=28)
        for b in (rm_btn, up_btn, dn_btn, ed_btn, wt_btn):
            b.pack(side=tk.LEFT, padx=(0, 5))

        w.protocol("WM_DELETE_WINDOW", close_macros)
        w.bind("<Escape>", lambda e: close_macros())
        load_selected()

    def open_big_screen(self):
        w, new = self._toplevel("bigscreen", "MPC Live Screen (1280x800)", "1280x800")
        if not new:
            return
        self.big_label = tk.Label(w, bg="#000000", fg="#888888", text="Waiting for MPC screen...",
                                  font=("Segoe UI", 12), bd=0, highlightthickness=0)
        self.big_label.pack(fill=tk.BOTH, expand=True)
        self.big_label.bind("<ButtonPress-1>", self._big_down)
        self.big_label.bind("<B1-Motion>", self._big_move)
        self.big_label.bind("<ButtonRelease-1>", self._big_up)
        self.big_label.configure(cursor="hand2")
        if HAVE_PIL and self._last_frame_pil is not None:
            self._update_big_screen(self._last_frame_pil)

    def open_obs(self):
        if self._obs_server is None:
            server = None
            for port in (OBS_PORT, 0):
                try:
                    server = make_obs_server(self, port)
                    break
                except OSError:
                    server = None
            if server is None:
                messagebox.showerror(APP_NAME, "Could not start the local OBS output server.", parent=self.root)
                return
            self._obs_server = server
            actual = server.server_address[1]
            self._obs_url = "http://localhost:%d/obs" % actual
            threading.Thread(target=server.serve_forever, kwargs={"poll_interval": 0.2},
                             daemon=True).start()
        w, new = self._toplevel("obs", "OBS output", "760x540")
        if not new:
            return
        self._dialog_header(w, "Streaming output", "OBS browser source",
                            "In OBS: Sources \u2192 + \u2192 Browser, then paste one of these URLs. Keep MPC Virtual Controller open.")

        def add_url_row(title, url, hint):
            card, body = _ui_card(w, None, {"fill": "x", "padx": 18, "pady": (0, 10)})
            tk.Label(body, text=title, bg=CARD_BG, fg=FG,
                     font=("Segoe UI", 10, "bold")).pack(anchor="w")
            row = tk.Frame(body, bg=CARD_BG)
            row.pack(fill=tk.X, pady=(6, 4))
            var = tk.StringVar(value=url)
            ent = _ui_entry(row, var, width=54, font=("Consolas", 10))
            ent.pack(side=tk.LEFT, fill=tk.X, expand=True, ipady=5, padx=(0, 8))

            def copy_it():
                try:
                    self.root.clipboard_clear()
                    self.root.clipboard_append(var.get())
                    self.set_status("OBS URL copied: %s" % var.get())
                except Exception as e:
                    self.set_status("Clipboard failed: %s" % e, error=True)

            RoundButton(row, "Copy", copy_it, accent=True, bg=CARD_BG,
                        width=82, height=31).pack(side=tk.LEFT)
            tk.Label(body, text=hint, bg=CARD_BG, fg=MUTED,
                     font=("Segoe UI", 8)).pack(anchor="w")

        base = self._obs_url or ""
        add_url_row("Full controller view", base,
                    "Buttons, pads/LEDs, live screen and click trail. Use 1280 x 800 in the Browser source.")
        add_url_row("Clean MPC screen only", base + "?view=screen",
                    "The clean 1280 x 800 screen stream, with no panel or trail overlay.")

        card, body = _ui_card(w, "Sound", {"fill": "x", "padx": 18, "pady": (0, 10)})
        tk.Label(body, text="With MPC LINK AUDIO running on hakai, tick Control audio via OBS in the Browser source.\n"
                            "On first use allow linkaudio-rx through Windows Firewall. Without a Link Audio sender the page is silent.",
                 bg=CARD_BG, fg=DIM, justify=tk.LEFT, font=("Segoe UI", 9)).pack(anchor="w")
        bf = tk.Frame(w, bg=BG)
        bf.pack(anchor="e", padx=18, pady=(4, 14))
        RoundButton(bf, "Close", lambda: self._close_popup("obs", w), primary=True,
                    bg=BG, width=110, height=32).pack()

    def toggle_expander(self):
        if not _has_wide_layout(getattr(self, "model", "one")):
            self.set_status("Expand/Contract is for the MPC One and Force panels")
            return
        self.set_layout("square" if self.layout_mode == "wide" else "wide")

    def set_layout(self, mode):
        if mode not in ("square", "wide") or mode == self.layout_mode:
            return
        self.layout_mode = mode
        cfg = load_config()
        cfg["layout"] = mode
        save_config(cfg)
        pad_colors = dict(self.pad_colors)
        button_leds = dict(self.button_leds)
        # Live III / Force: keep the mirrored lights and knob positions across the rebuild
        kept = {k: getattr(self, k) for k in ("pad_zones", "seq_colours", "dev_button_leds", "qlink_dot_values",
                                              "strip_light_values", "_knob_angles") if hasattr(self, k)}
        self._build_model()
        if getattr(self, "device_layout", None):
            self.__dict__.update(kept)
        self.pad_colors = pad_colors
        self.button_leds = button_leds
        if HAVE_PIL:
            self._panel_base_img = self._render_panel_base()
        self.root.geometry(_main_window_geometry(self.root, mode == "wide",
                                                 self._wide_aspect() if mode == "wide" else None))
        try:
            self.root.update_idletasks()
            self._pending_canvas_size = (max(1, self.canvas.winfo_width()), max(1, self.canvas.winfo_height()))
            self._do_resize()
        except Exception:
            pass
        self._sync_expander_label()
        self.set_status("Layout: %s" % ("widescreen (expanded)" if mode == "wide" else "square panel"))

    def apply_skin(self, key):
        if key not in SKINS:
            return
        self.skin_key = key
        self.skin = SKINS[key]
        cfg = load_config()
        cfg["skin"] = key
        save_config(cfg)
        if HAVE_PIL and self._panel_base_img is not None:
            self._panel_base_img = self._render_panel_base()
            if self._scale:
                pw = max(1, int(round(self.design_w * self._scale)))
                ph = max(1, int(round(self.design_h * self._scale)))
                resized = self._panel_base_img.resize((pw, ph), _LANCZOS)
                self._panel_photo = ImageTk.PhotoImage(resized)
                if self._bg_item is not None:
                    self.canvas.itemconfigure(self._bg_item, image=self._panel_photo)
                self._layout_pads()
                self._layout_button_leds()
                self._layout_dynamic()
                self._update_screen_photo()

    def _audio_status_text(self):
        player = getattr(self, "audio_player", None)
        rec = getattr(self, "audio", None)
        if player is None or rec is None:
            return "Desktop playback is not available."
        st = player.status()
        rs = rec.status()
        if not st.get("enabled"):
            return "Desktop playback is off."
        if st.get("error"):
            return "Audio device error: %s" % st["error"]
        via = rs.get("via", "local")
        via_note = " via the MPC-side receiver (SSH)" if via == "remote" else ""
        if via == "rscreen" and not st.get("playing"):
            if rs.get("remote_error"):
                return "Remote Screen audio: %s." % rs["remote_error"]
            if not rs.get("running"):
                return "Connecting to the MPC's Remote Screen..."
            return "Remote Screen connected; waiting for audio samples..."
        if st.get("playing"):
            src = rs.get("source") or "Link Audio"
            rate = st.get("rate") or rs.get("rate") or 0
            nch = st.get("nch") or rs.get("nch") or 0
            out_name = audio_device_label(getattr(self, "audio_device", ""))
            return "Playing %s%s (%d Hz, %d ch) on %s." % (src, via_note, rate, nch, out_name)
        if not rs.get("running"):
            if via == "remote":
                msg = "Reconnecting the MPC-side Link Audio receiver (SSH)..."
                if rs.get("remote_error"):
                    msg += " " + str(rs["remote_error"]).rstrip(".") + "."
                return msg
            return "Waiting for the Link Audio receiver to start..."
        peers = rs.get("peers", 0)
        channels = rs.get("channels", 0)
        if peers == 0:
            msg = ("Waiting for Link Audio peers (0 found). MPC LINK AUDIO must be on and this PC "
                   "must share the MPC's LAN with multicast allowed.")
            if rs.get("remote_error"):
                msg += " " + str(rs["remote_error"]).rstrip(".") + "."
            return msg
        if channels == 0:
            return "Link Audio peers: %d; waiting for channels..." % peers
        src = rs.get("source")
        if src:
            return "Subscribed to %s%s; waiting for audio samples..." % (src, via_note)
        return "Link Audio peers: %d; waiting for MPC Main..." % peers

    def _audio_badge(self):
        player = getattr(self, "audio_player", None)
        rec = getattr(self, "audio", None)
        if player is None or rec is None:
            return "audio: n/a", MUTED
        st = player.status()
        rs = rec.status()
        if not st.get("enabled"):
            return "audio: off", MUTED
        if st.get("error"):
            return "audio: device error", ERR
        if st.get("playing"):
            return ("audio: playing (MPC relay)" if rs.get("via") == "remote" else "audio: playing"), GREEN
        if rs.get("via") == "rscreen":                 # audio from the MPC's screen sharing
            if rs.get("remote_error"):
                return "audio: Remote Screen - %s" % ("no Share Audio" if "Share Audio" in rs["remote_error"]
                                                      else "not connected"), ACCENT
            return ("audio: waiting for samples" if rs.get("running") else "audio: connecting"), ACCENT
        if not rs.get("running"):
            if rs.get("via") == "remote":
                return "audio: reconnecting (MPC relay)", ACCENT
            return "audio: starting", MUTED
        if rs.get("peers", 0) == 0:
            return "audio: no Link Audio peers", ACCENT
        if rs.get("channels", 0) == 0:
            return "audio: waiting for channels", ACCENT
        if rs.get("source"):
            return "audio: waiting for samples", ACCENT
        return "audio: connected", ACCENT

    def _update_audio_badge(self):
        try:
            text, color = self._audio_badge()
            self.audio_status_var.set(text)
            self.audio_status_label.configure(fg=color)
        except Exception:
            pass

    def open_settings(self):
        w, new = self._toplevel("settings", "Settings", "660x860")
        if not new:
            return
        for child in w.winfo_children():
            child.destroy()
        cfg = load_config()
        self._dialog_header(w, "Application", "Settings",
                            "Connection, audio, panel skin, and click-trail layers. Changes are saved in config.json.")
        footer = tk.Frame(w, bg=BG)
        footer.pack(side=tk.BOTTOM, fill=tk.X, padx=18, pady=(8, 14))
        content = ScrollFrame(w, bg=BG)
        content.pack(fill=tk.BOTH, expand=True)
        cards_parent = content.inner

        # ---- Connection card
        card, body = _ui_card(cards_parent, "Connection", {"fill": "x", "padx": 18, "pady": (0, 10)})
        tk.Label(body, text="MPC address (IP or hostname)", bg=CARD_BG, fg=FG,
                 font=("Segoe UI", 9)).pack(anchor="w")
        host_var = tk.StringVar(value=cfg.get("host", self.conn.host))
        ent = _ui_entry(body, host_var, width=36)
        ent.pack(fill=tk.X, pady=(6, 4), ipady=5)
        tk.Label(body, text="Applied on the next start (the current connection stays open).",
                 bg=CARD_BG, fg=MUTED, font=("Segoe UI", 8)).pack(anchor="w")

        # ---- Audio card
        card, body = _ui_card(cards_parent, "Audio", {"fill": "x", "padx": 18, "pady": (0, 10)})
        audio_var = tk.BooleanVar(value=bool(getattr(self, "desktop_audio_enabled", True)))
        audio_status_var = tk.StringVar(value=self._audio_status_text())

        def audio_changed():
            self.desktop_audio_enabled = bool(audio_var.get())
            try:
                self.audio_player.set_enabled(self.desktop_audio_enabled)
            except Exception:
                pass
            c = load_config()
            c["audio"] = self.desktop_audio_enabled
            save_config(c)
            self.set_status("Desktop audio: %s" % ("on" if self.desktop_audio_enabled else "off"))
            audio_status_var.set(self._audio_status_text())

        RoundCheck(body, "Play MPC audio on this PC", audio_var, audio_changed,
                   bg=CARD_BG).pack(anchor="w")
        tk.Label(body, text="Output device", bg=CARD_BG, fg=FG,
                 font=("Segoe UI", 9)).pack(anchor="w", pady=(8, 0))
        default_label = "Windows default output"
        devices = list_waveout_devices()
        asio_devices = [name for name, _clsid in list_asio_devices()]
        device_labels = [default_label]
        label_to_device = {default_label: ""}
        for d in devices:
            label = "waveOut: " + d
            if label not in label_to_device:
                device_labels.append(label)
                label_to_device[label] = d
        for name in asio_devices:
            label = "ASIO: " + name
            if label not in label_to_device:
                device_labels.append(label)
                label_to_device[label] = "asio:" + name
        cur_device = getattr(self, "audio_device", "") or ""
        if cur_device:
            matching = [lbl for lbl, val in label_to_device.items() if val == cur_device]
            if matching:
                cur_label = matching[0]
            else:
                if cur_device.startswith("asio:"):
                    cur_label = "ASIO: %s (not found)" % cur_device[5:]
                else:
                    cur_label = "waveOut: %s (not connected)" % cur_device
                device_labels.append(cur_label)
                label_to_device[cur_label] = cur_device
        else:
            cur_label = default_label
        device_var = tk.StringVar(value=cur_label)

        def device_selected(label):
            dev = label_to_device.get(label, "")
            self.audio_device = dev
            try:
                self.audio_player.set_device(dev)
            except Exception:
                pass
            c = load_config()
            c["audio_device"] = dev
            save_config(c)
            self.set_status("Audio output: %s" % (label,))
            audio_status_var.set(self._audio_status_text())

        om = tk.OptionMenu(body, device_var, *device_labels, command=device_selected)
        om.configure(bg=FIELD_BG, fg=FG, activebackground=CARD_EDGE, activeforeground=FG,
                     relief=tk.FLAT, bd=0, highlightthickness=1, highlightbackground=CARD_EDGE,
                     font=("Segoe UI", 9), anchor="w", padx=6, pady=4)
        om["menu"].configure(bg=FIELD_BG, fg=FG, activebackground=ACCENT, activeforeground="#000000",
                             font=("Segoe UI", 9))
        om.pack(fill=tk.X, pady=(6, 4))
        tk.Label(body, textvariable=audio_status_var, bg=CARD_BG, fg=DIM,
                 justify=tk.LEFT, wraplength=560, font=("Segoe UI", 8)).pack(anchor="w", pady=(4, 2))
        tk.Label(body, text="Windows waveOut or installed ASIO driver on this PC. Default follows the Windows "
                            "default output; a disconnected waveOut device falls back to it; ASIO errors are shown "
                            "above. Source: MPC LINK AUDIO over the local network.",
                 bg=CARD_BG, fg=MUTED, justify=tk.LEFT, wraplength=560,
                 font=("Segoe UI", 8)).pack(anchor="w")

        # ---- Live screen card
        card, body = _ui_card(cards_parent, "Live screen", {"fill": "x", "padx": 18, "pady": (0, 10)})
        if getattr(self, "rs", None) is not None:
            tk.Label(body, text="Using the MPC's Remote Screen screen sharing (--screen akai). The Fast screen "
                                "option applies to the add-in screen stream only.",
                     bg=CARD_BG, fg=MUTED, justify=tk.LEFT, wraplength=560,
                     font=("Segoe UI", 8)).pack(anchor="w")
        else:
            screen_fast_var = tk.BooleanVar(value=bool(getattr(self, "screen_fast", False)))

            def screen_fast_changed():
                self.set_screen_fast(bool(screen_fast_var.get()))

            RoundCheck(body, "Fast screen (640x400, lower latency)", screen_fast_var,
                       screen_fast_changed, bg=CARD_BG).pack(anchor="w", pady=(0, 2))
            tk.Label(body, text="Streams half-resolution frames (640x400 at up to 30 fps) instead of full 1280x800, "
                                "cutting MPC PNG time and network traffic. Takes effect immediately.",
                     bg=CARD_BG, fg=MUTED, justify=tk.LEFT, wraplength=560,
                     font=("Segoe UI", 8)).pack(anchor="w")

        # ---- Panel skin card
        card, body = _ui_card(cards_parent, "Panel skin", {"fill": "x", "padx": 18, "pady": (0, 10)})
        skin_var = tk.StringVar(value=self.skin_key)
        swatches = {"red": "#a51e25", "blue": "#1e4aa8", "gold": "#b98d3a",
                    "black": "#2b2c2f", "renaissance": "#d6d4cb", "colorblind": "#1f273a", "cream": "#e6dcc4"}
        grid = tk.Frame(body, bg=CARD_BG)
        grid.pack(fill=tk.X)
        grid.grid_columnconfigure(0, weight=1, uniform="skin")
        grid.grid_columnconfigure(1, weight=1, uniform="skin")
        skin_cards = {}

        def paint_skin_cards():
            chosen = skin_var.get()
            for k, (f, cv, lbl) in skin_cards.items():
                sel = (k == chosen)
                col = "#20242b" if sel else CARD_BG
                f.configure(bg=col, highlightbackground=(ACCENT if sel else CARD_EDGE))
                cv.configure(bg=col)
                lbl.configure(bg=col, fg=("#ffffff" if sel else BTN_FG))

        for idx, key in enumerate(SKIN_ORDER):
            cell = tk.Frame(grid, bg=CARD_BG, highlightthickness=1,
                            highlightbackground=CARD_EDGE, cursor="hand2")
            cell.grid(row=idx // 2, column=idx % 2, sticky="ew", padx=4, pady=3)
            cv = tk.Canvas(cell, width=24, height=24, bg=CARD_BG,
                           highlightthickness=0, bd=0, cursor="hand2")
            cv.pack(side=tk.LEFT, padx=(9, 8), pady=6)
            cv.create_oval(3, 3, 21, 21, fill=swatches.get(key, "#444"),
                           outline="#888888", width=1)
            lbl = tk.Label(cell, text=SKINS[key]["name"], bg=CARD_BG, fg=BTN_FG,
                           font=("Segoe UI", 9), anchor="w", cursor="hand2")
            lbl.pack(side=tk.LEFT, fill=tk.X, expand=True, padx=(0, 8))

            def pick(k=key):
                skin_var.set(k)
                paint_skin_cards()
                self.apply_skin(k)
                self.set_status("Skin: %s" % SKINS[k]["name"])

            for part in (cell, cv, lbl):
                part.bind("<ButtonPress-1>", lambda e, p=pick: p())
            skin_cards[key] = (cell, cv, lbl)
        paint_skin_cards()
        tk.Label(body, text="Skins apply immediately and are saved to config.json.",
                 bg=CARD_BG, fg=MUTED, font=("Segoe UI", 8)).pack(anchor="w", pady=(4, 0))

        # ---- Click trail card
        card, body = _ui_card(cards_parent, "Click trail", {"fill": "x", "padx": 18, "pady": (0, 10)})
        tk.Label(body, text="Shown in the app and in the OBS controller view.",
                 bg=CARD_BG, fg=MUTED, font=("Segoe UI", 8)).pack(anchor="w", pady=(0, 4))
        trail_var = tk.BooleanVar(value=self.trail_enabled)
        trail_screen_var = tk.BooleanVar(value=self.trail_screen)
        trail_controls_var = tk.BooleanVar(value=self.trail_controls)
        trail_hardware_var = tk.BooleanVar(value=self.trail_hardware)
        trail_sync_var = tk.BooleanVar(value=getattr(self, "trail_sync", True))

        def trail_changed():
            self.trail_enabled = bool(trail_var.get())
            self.trail_screen = bool(trail_screen_var.get())
            self.trail_controls = bool(trail_controls_var.get())
            self.trail_hardware = bool(trail_hardware_var.get())
            c = load_config()
            c["trail"] = self.trail_enabled
            c["trail_screen"] = self.trail_screen
            c["trail_controls"] = self.trail_controls
            c["trail_hardware"] = self.trail_hardware
            save_config(c)
            self.set_status("Click trail: %s" % ("on" if self.trail_enabled else "off"))

        RoundCheck(body, "Enable trail", trail_var, trail_changed, bg=CARD_BG).pack(anchor="w", pady=(0, 4))

        def trail_sync_changed():
            self.trail_sync = bool(trail_sync_var.get())
            c = load_config()
            c["trail_sync"] = self.trail_sync
            save_config(c)
            self.set_status("Trail audio sync: %s" % ("on" if self.trail_sync else "off"))

        RoundCheck(body, "Align trails with audio output", trail_sync_var,
                   trail_sync_changed, bg=CARD_BG).pack(anchor="w", pady=(0, 1))
        tk.Label(body, text="Delays each mark by the current audio buffering so it lands with the sound (turn off for instant marks).",
                 bg=CARD_BG, fg=MUTED, font=("Segoe UI", 8)).pack(anchor="w", pady=(0, 4))
        tk.Frame(body, bg=CARD_EDGE, height=1).pack(fill=tk.X, pady=(2, 5))

        swatch_labels = {}

        def save_trail_colors():
            c = load_config()
            c["audio"] = self.desktop_audio_enabled
            c["trail_color_screen"] = self.trail_colors["screen"]
            c["trail_color_controls"] = self.trail_colors["controls"]
            c["trail_color_hardware"] = self.trail_colors["hardware"]
            save_config(c)

        def set_trail_color(key, color):
            self.trail_colors[key] = color
            sw = swatch_labels.get(key)
            if sw is not None:
                try:
                    sw.configure(bg=color)
                except Exception:
                    pass
            save_trail_colors()

        def pick_trail_color(key, label):
            res = colorchooser.askcolor(color=self.trail_colors[key],
                                        title="Trail colour - " + label, parent=w)
            if res and res[1]:
                set_trail_color(key, res[1].lower())

        def apply_palette(palette):
            for k in ("screen", "controls", "hardware"):
                self.trail_colors[k] = palette[k]
                sw = swatch_labels.get(k)
                if sw is not None:
                    try:
                        sw.configure(bg=palette[k])
                    except Exception:
                        pass
            save_trail_colors()
            self.set_status("Trail colours: %s" % ("colorblind-friendly" if palette is COLORBLIND_TRAIL_COLORS else "default"))

        for text, var, key, label in (
                ("Computer touch trail (MPC touchscreen)", trail_screen_var, "screen", "screen"),
                ("Human touch trail (buttons, pads, knobs, dial)", trail_controls_var, "controls", "panel"),
                ("MPC direct touch trail (real hardware controls)", trail_hardware_var, "hardware", "hardware")):
            row = tk.Frame(body, bg=CARD_BG)
            row.pack(fill=tk.X, pady=2)
            RoundCheck(row, text, var, trail_changed, bg=CARD_BG).pack(side=tk.LEFT)
            RoundButton(row, "Colour...", lambda k=key, t=label: pick_trail_color(k, t),
                        bg=CARD_BG, width=88, height=26, pad=10, min_width=60).pack(side=tk.RIGHT)
            sw = tk.Label(row, text="", width=4, bg=self.trail_colors[key],
                          highlightthickness=1, highlightbackground="#6a7380", bd=0,
                          cursor="hand2")
            sw.pack(side=tk.RIGHT, padx=(0, 8))
            sw.bind("<ButtonPress-1>", lambda e, k=key, t=label: pick_trail_color(k, t))
            swatch_labels[key] = sw
        tk.Label(body, text="Colours save to config.json. Hardware trail reads physical controls via the USB monitor.",
                 bg=CARD_BG, fg=MUTED, font=("Segoe UI", 8)).pack(anchor="w", pady=(5, 5))
        pal_row = tk.Frame(body, bg=CARD_BG)
        pal_row.pack(anchor="w")
        RoundButton(pal_row, "Colorblind palette", lambda: apply_palette(COLORBLIND_TRAIL_COLORS),
                    bg=CARD_BG, height=26).pack(side=tk.LEFT)
        RoundButton(pal_row, "Default colours", lambda: apply_palette(DEFAULT_TRAIL_COLORS),
                    bg=CARD_BG, height=26).pack(side=tk.LEFT, padx=(8, 0))

        def save():
            new_host = host_var.get().strip()
            c = load_config()
            if new_host:
                c["host"] = new_host
            c["skin"] = self.skin_key
            c["trail"] = self.trail_enabled
            c["trail_screen"] = self.trail_screen
            c["trail_controls"] = self.trail_controls
            c["trail_hardware"] = self.trail_hardware
            c["trail_sync"] = getattr(self, "trail_sync", True)
            c["screen_fast"] = bool(getattr(self, "screen_fast", False))
            c["trail_color_screen"] = self.trail_colors["screen"]
            c["trail_color_controls"] = self.trail_colors["controls"]
            c["trail_color_hardware"] = self.trail_colors["hardware"]
            save_config(c)
            if new_host and new_host != self.conn.host:
                self.set_status("Settings saved - new MPC address applies on next start")
            else:
                self.set_status("Settings saved")
            self._close_popup("settings", w)

        RoundButton(footer, "Save", save, primary=True, bg=BG, width=108, height=32).pack(side=tk.RIGHT)
        RoundButton(footer, "Close", lambda: self._close_popup("settings", w),
                    bg=BG, width=96, height=32).pack(side=tk.RIGHT, padx=(0, 8))

        def _bind_wheel(widget):
            widget.bind("<MouseWheel>", lambda e: content.canvas.yview_scroll(int(-e.delta / 120), "units"), add="+")
            for ch in widget.winfo_children():
                _bind_wheel(ch)
        _bind_wheel(w)

        def refresh_audio_status():
            try:
                if not w.winfo_exists():
                    return
                audio_status_var.set(self._audio_status_text())
                w.after(800, refresh_audio_status)
            except Exception:
                pass
        refresh_audio_status()

    def open_diagnostics(self):
        w, new = self._toplevel("diag", "MPC diagnostics", "940x700")
        if not new:
            return
        try:
            fresh = json.loads(self.conn.get("/info", timeout=1.0))
            if isinstance(fresh, dict):
                self.info = fresh
        except Exception:
            pass
        self._dialog_header(w, "Connection tools", "Diagnostics",
                            "Capture raw control-surface events from the MPC and inspect connection health.")
        card, body = _ui_card(w, "Capture", {"fill": "x", "padx": 18, "pady": (0, 10)})
        tk.Label(body, text="Capture records notes and controllers from the MPC control surface. To test Q-Links:\n"
                            "1) click Start capture   2) keep hands off ~4 s   3) turn each Q-Link knob slowly, e.g. 10 clicks\n"
                            "clockwise then 10 back   4) touch each Q-Link knob lightly   5) wait for the capture to finish.",
                 bg=CARD_BG, fg=DIM, justify=tk.LEFT, font=("Segoe UI", 9)).pack(anchor="w", pady=(0, 8))
        row = tk.Frame(body, bg=CARD_BG)
        row.pack(fill=tk.X)
        tk.Label(row, text="Duration (s)", bg=CARD_BG, fg=FG,
                 font=("Segoe UI", 9)).pack(side=tk.LEFT, padx=(0, 6))
        self._diag_dur_var = tk.StringVar(value="15")
        dur = _ui_entry(row, self._diag_dur_var, width=4, font=("Segoe UI", 10))
        dur.pack(side=tk.LEFT, ipady=4, padx=(0, 12))
        self._diag_capture_btn = RoundButton(row, "Start capture", self.start_capture, primary=True,
                                             bg=CARD_BG, width=140, height=32)
        self._diag_capture_btn.pack(side=tk.LEFT, padx=(0, 6))
        RoundButton(row, "SSH health report", self.health_report, bg=CARD_BG,
                    height=32).pack(side=tk.LEFT, padx=(0, 6))
        RoundButton(row, "Upload buttons profile", self.upload_profile, bg=CARD_BG,
                    height=32).pack(side=tk.LEFT)

        card, body = _ui_card(w, "Output", {"fill": "both", "expand": True, "padx": 18, "pady": (0, 14)})
        text_wrap = tk.Frame(body, bg=CARD_BG)
        text_wrap.pack(fill=tk.BOTH, expand=True)
        self._diag_text = tk.Text(text_wrap, bg=FIELD_BG, fg="#d8d8d8", insertbackground=FG,
                                  relief=tk.FLAT, wrap=tk.WORD, font=("Consolas", 9), height=12,
                                  highlightthickness=1, highlightbackground=CARD_EDGE, bd=0,
                                  padx=10, pady=8)
        vs = DarkScrollbar(text_wrap, command=self._diag_text.yview, width=14, bg=FIELD_BG)
        self._diag_text.configure(yscrollcommand=vs.set)
        self._diag_text.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        vs.pack(side=tk.RIGHT, fill=tk.Y, padx=(6, 0))
        if getattr(self, "rs", None) is not None:
            cap_line = "Screen stream: MPC Remote Screen (screen sharing), full resolution."
        else:
            cap_warn, cap_text = screen_cap_warning(getattr(self, "info", {}))
            cap_line = ("WARNING: " if cap_warn else "") + cap_text
        self._diag_show("Captures are saved in %s\n\nAudio: %s\n%s\n" % (
            CAPTURE_DIR, self._audio_status_text(), cap_line))

    def _diag_show(self, text, save_prefix=None):
        try:
            if self._diag_text is None or not self._diag_text.winfo_exists():
                return
        except Exception:
            return
        if save_prefix:
            try:
                os.makedirs(CAPTURE_DIR, exist_ok=True)
                fn = os.path.join(CAPTURE_DIR, "%s_%s.txt" % (save_prefix, datetime.datetime.now().strftime("%Y%m%d_%H%M%S")))
                with open(fn, "w", encoding="utf-8") as f:
                    f.write(text)
                text = text + "\n\n[saved to %s]" % fn
            except Exception as e:
                text = text + "\n\n[save failed: %s]" % e
        self._diag_text.configure(state=tk.NORMAL)
        self._diag_text.delete("1.0", tk.END)
        self._diag_text.insert("1.0", text)
        self._diag_text.configure(state=tk.DISABLED)

    def start_capture(self):
        try:
            sec = max(3, min(30, int(float(self._diag_dur_var.get()))))
        except Exception:
            sec = 15
        if self._diag_capture_btn is not None:
            self._diag_capture_btn.set_enabled(False)
        self.set_status("Listening to MPC controls for %d s - turn Q-Links now..." % sec)
        self._diag_show("Listening for %d s... turn the Q-Link knobs slowly, touch them, press a few buttons." % sec)

        def done(text, err):
            if self._diag_capture_btn is not None:
                self._diag_capture_btn.set_enabled(True)
            if err is not None:
                self._diag_show("Capture failed: %s" % err)
                self.set_status("Capture failed: %s" % err, error=True)
            else:
                self._diag_show(text, save_prefix="qlink_capture")
                self.set_status("Capture complete (%d s)." % sec)
        self.submit(lambda: self.conn.listen_controls(sec * 1000), done)

    def health_report(self):
        self.set_status("Collecting SSH health report...")
        cmd = (
            "date; uptime; uname -a; pidof MPC; "
            "echo '--- power ---'; cat /sys/class/power_supply/az01-ac-power/online 2>/dev/null; "
            "for h in /sys/class/hwmon/hwmon*; do echo \"$h: $(cat $h/name 2>/dev/null)\"; "
            "cat $h/in*_input 2>/dev/null; done; "
            "echo '--- asound midi0 ---'; cat /proc/asound/card0/midi0; "
            "echo '--- usb 1-1 ---'; cat /sys/bus/usb/devices/1-1/idVendor /sys/bus/usb/devices/1-1/idProduct "
            "/sys/bus/usb/devices/1-1/manufacturer /sys/bus/usb/devices/1-1/product "
            "/sys/bus/usb/devices/1-1/speed /sys/bus/usb/devices/1-1/bMaxPower 2>/dev/null; "
            "echo '--- usb errors in kernel log ---'; dmesg | grep -i -E 'usb|midi|overrun|xrun|reset|disconnect|error|fail' | tail -n 80; "
            "echo '--- acvs errors ---'; journalctl -u acvs --no-pager 2>&1 | grep -i -E 'error|fail|midi|qlink|usb|overrun' | tail -n 80; "
            "echo '--- seq clients ---'; cat /proc/asound/seq/clients"
        )

        def done(text, err):
            if err is not None:
                self._diag_show("Health report failed: %s" % err)
                self.set_status("Health report failed: %s" % err, error=True)
            else:
                self._diag_show(text, save_prefix="health")
                self.set_status("Health report complete.")
        self.submit(lambda: self.conn.ssh_run(cmd), done)

    def profile_missing(self):
        """Names of this model's buttons.conf that the MPC's addin does not know (not uploaded yet, or a profile
        for another model)."""
        want = []
        try:
            with open(self.profile_path, encoding="ascii") as f:
                for line in f:
                    line = line.split("#", 1)[0].strip()
                    if "=" in line:
                        want.append(line.split("=", 1)[0].strip())
        except Exception:
            return []
        have = set(self.buttons) | set(self.knobs or [])
        return [n for n in want if n not in have]

    def _check_profile(self):
        """Live III / Force: offer to upload the model's button profile when the addin lacks it."""
        if self._closing:
            return
        missing = self.profile_missing()
        if not missing:
            return
        title = MODELS.get(self.model, self.model)
        if not messagebox.askyesno(
                APP_NAME,
                "The MPC Remote add-in on %s doesn't have the %s button profile yet (%d of its controls are "
                "missing, e.g. %s).\n\nUpload it now? This replaces /data/mpc-addins/remote/buttons.conf on the "
                "MPC (over SSH). You can also do it later from Diagnostics." % (
                    self.conn.host, title, len(missing), ", ".join(missing[:3])), parent=self.root):
            self.set_status("%s profile not uploaded: some buttons won't work (Diagnostics > Upload profile)" % title)
            return
        self.set_status("Uploading the %s profile..." % title)

        def done(text, err):
            if err is not None:
                self.set_status("Profile upload failed: %s" % err, error=True)
                return
            try:
                self.buttons = self.conn.list_buttons()
                self.available = set(self.buttons)
                self.knobs = self.conn.list_knobs()
            except Exception:
                pass
            left = self.profile_missing()
            self.set_status(text + (" All %s controls are available." % title if not left else
                                    " Still missing: %s" % ", ".join(left[:4])), error=bool(left))
        self.submit(lambda: self.conn.upload_profile(self.profile_path), done)

    def upload_profile(self):
        self.set_status("Uploading buttons.conf...")

        def done(text, err):
            if err is not None:
                self.set_status("Profile upload failed: %s" % err, error=True)
            else:
                self.set_status(text)
                try:
                    self.buttons = self.conn.list_buttons()
                    self.available = set(self.buttons)
                    self.knobs = self.conn.list_knobs()
                    self._diag_show(text + "\nButtons: %d\nKnobs: %s" % (len(self.buttons), ", ".join(self.knobs)))
                except Exception as e:
                    self._diag_show(text + "\n(reload failed: %s)" % e)
        self.submit(lambda: self.conn.upload_profile(self.profile_path or PROFILE_PATH), done)

    # ------------------------------------------------------------- close
    def _close_when_saved(self):
        t = getattr(self, "_closing_after_record", None)
        if t is not None and t.is_alive():
            self.root.after(200, self._close_when_saved)
            return
        self._closing_after_record = None
        self.on_close()

    # ------------------------------------------------- MPC screen sharing (--screen akai)
    def _rs_frame(self, im):
        """A screen-sharing frame (on its thread): hand it to the normal frame path as PNG, so the canvas,
        big screen and OBS screen view work as with the addin's stream."""
        buf = io.BytesIO()
        im.save(buf, "PNG", compress_level=1)
        self._accept_screen_frame(buf.getvalue())

    def _rs_audio(self, rate, channels, position, pcm):
        if isinstance(self.audio, rscreen.RemoteScreenAudio):
            self.audio.feed(rate, channels, pcm)

    def _route_touch_to_rscreen(self):
        """Send screen touches over screen sharing while it is connected (else through the addin as before)."""
        conn, rs = self.conn, self.rs
        orig = (conn.touch_down, conn.touch_move, conn.touch_up)
        last = [0, 0]

        def down(x, y):
            last[:] = [x, y]
            return rs.touch(0, x, y) if rs.connected() else orig[0](x, y)

        def move(x, y):
            last[:] = [x, y]
            return rs.touch_move(0, x, y) if rs.connected() else orig[1](x, y)

        def up():
            return rs.touch_up(0, *last) if rs.connected() else orig[2]()
        conn.touch_down, conn.touch_move, conn.touch_up = down, move, up

    def _rs_status(self, text):
        """Remote Screen connection status on the UI thread: status bar plus a notice on the screen."""
        msg = text.replace("screen sharing: ", "")
        self.set_status("Remote Screen: " + msg)
        if text.startswith("screen sharing: "):
            if getattr(self, "rs", None) is not None and self.rs.auth_failed:
                self._set_screen_notice("Remote Screen password refused", msg + "\nWaiting for the password...",
                                        error=True)
            else:
                self._set_screen_notice("Remote Screen unavailable", msg + "\nReconnecting...", error=True)

    def _watch_rscreen(self):
        """Reconnect after a drop (MPC restart, network), but not with a password the MPC refused."""
        if self._closing or self.rs is None:
            return
        if not self.rs.running():
            if self.rs.auth_failed:
                self._set_screen_notice("Remote Screen password refused", "Enter the password to reconnect.",
                                        error=True)
                pw = ask_password(self.root, self.conn.host, again=True)
                if pw is None:
                    self.set_status("Remote Screen: password refused; screen sharing stopped", error=True)
                    self._set_screen_notice("Remote Screen password refused", "Screen sharing stopped.", error=True)
                    return
                self.rs.password = pw
                remember_rscreen_password(self.conn.host, pw)
            else:
                err = getattr(self.rs, "error", None)
                if err:
                    self._set_screen_notice("Remote Screen disconnected", str(err) + "\nReconnecting...", error=True)
            self.rs.auth_failed = False
            self.rs.error = None
            self.rs.start()
        self.root.after(5000, self._watch_rscreen)

    # ------------------------------------------------- recording
    def _grab_window(self):
        with self._obs_capture_lock:
            if not self._top_hwnd:
                h = self.root.winfo_id()
                parent = ctypes.windll.user32.GetParent(h)
                self._top_hwnd = parent or h
            return capture_window_client(self._top_hwnd)

    def toggle_record(self):
        if self.recorder is None:
            if os.name != "nt":
                self.set_status("Recording captures the window and needs Windows", error=True)
                return
            name = "MPC"
            rec = recorder.Recorder(self._grab_window, self.audio, name=name)
            try:
                rec.start()
            except Exception as e:
                self.set_status("Record failed: %s" % e, error=True)
                return
            self.recorder = rec
            if self.record_btn is not None:
                self.record_btn.set_text("Stop")
            self.set_status("Recording the window %s to %s" % (
                "with audio" if self.audio is not None else "without audio", rec.path))
        else:
            rec, self.recorder = self.recorder, None
            if self.record_btn is not None:
                self.record_btn.set_text("Record")
            self.set_status("Saving the recording...")
            rec.finish(lambda path, err: self.post(lambda: self.set_status(
                ("Saved %s" % path) if err is None else ("Recording failed: %s" % err), error=err is not None)))

    def on_close(self):
        if self._closing:
            return
        pending = getattr(self, "_closing_after_record", None)
        if self.recorder is None and pending is not None and pending.is_alive():
            return                                   # the save worker calls _close_when_saved() when done
        if self.recorder is not None:                # finish the file in the background, then close
            rec, self.recorder = self.recorder, None
            self.set_status("Saving the recording before closing...")
            self._closing_after_record = rec.finish(lambda path, err: None)
            self._close_when_saved()
            return
        self._closing = True
        if self.rs is not None:
            try:
                self.rs.stop()
            except Exception:
                pass
        try:
            if self._macro_recording is not None:
                self._macro_recording = None
                save_macros(self.macros)
            if self._macro_play_stop is not None:
                self._macro_play_stop.set()
        except Exception:
            pass
        try:
            if self._screen_touch_down:
                self.conn.touch_up()
            for name in list(self.latched):
                self.conn.button(name, action="up")
            for idx in list(self._qlink_active):
                try:
                    self.conn.button(self.touch_names[idx], action="up")
                except Exception:
                    pass
        except Exception:
            pass
        self.latched.clear()
        self._qlink_active.clear()
        try:
            if self._led_proc is not None and self._led_proc.poll() is None:
                self._led_proc.terminate()
        except Exception:
            pass
        try:
            with self._ql_cond:
                self._ql_cond.notify_all()
        except Exception:
            pass
        try:
            with self._obs_cond:
                self._obs_cond.notify_all()
        except Exception:
            pass
        try:
            if self._obs_server is not None:
                self._obs_server.shutdown()
                self._obs_server.server_close()
                self._obs_server = None
        except Exception:
            pass
        try:
            self.audio_player.close()
        except Exception:
            pass
        try:
            self.audio.close()
        except Exception:
            pass
        try:
            self.conn.close()
        except Exception:
            pass
        try:
            self.root.destroy()
        except Exception:
            pass


def connect_mpc(root, conn):
    """Connect; if the add-in needs loading on new firmware, ask before restarting the MPC app."""
    try:
        return conn.connect()
    except AddinNeedsRestart as e:
        if not messagebox.askyesno(APP_NAME, str(e)):
            return None
        note = tk.Toplevel(root)
        note.title(APP_NAME)
        note.configure(bg=BG)
        note.resizable(False, False)
        try:
            note.attributes("-topmost", True)
        except Exception:
            pass
        box = tk.Frame(note, bg=CARD_BG, highlightbackground=CARD_EDGE, highlightthickness=1)
        box.pack(padx=16, pady=16)
        tk.Label(box, text="LOADING ADD-INS", bg=CARD_BG, fg=ACCENT,
                 font=("Segoe UI", 8, "bold")).pack(anchor="w", padx=18, pady=(14, 0))
        tk.Label(box, text="Connecting to the MPC...", bg=CARD_BG, fg=FG,
                 font=("Segoe UI", 12, "bold")).pack(anchor="w", padx=18, pady=(2, 0))
        tk.Label(box, text="The MPC app is restarting; this can take up to a minute.",
                 bg=CARD_BG, fg=DIM, font=("Segoe UI", 9)).pack(anchor="w", padx=18, pady=(4, 14))
        try:
            note.update_idletasks()
            note.update()
        except Exception:
            pass
        try:
            return conn.connect(force_addin=True)
        finally:
            try:
                note.destroy()
            except Exception:
                pass


def main(argv=None):
    ap = argparse.ArgumentParser(description="%s %s: remote screen, hardware buttons and Q-Links for MPC One / One+"
                                 % (APP_NAME, APP_VERSION))
    ap.add_argument("--host", default=None,
                    help="MPC address (IP or hostname); defaults to $MPC_HOST or the saved config.json")
    ap.add_argument("--user", default=os.environ.get("MPC_SSH_USER", "root"), help="SSH user (default root)")
    ap.add_argument("--screen", choices=("addin", "akai"), default=None,
                    help="screen source: the addin's stream (default) or the MPC's own screen sharing, which also "
                         "brings touch and audio (Preferences > Enhancements > Remote Screen; a direct TCP "
                         "connection to the MPC's port 7447, outside the SSH tunnel)")
    ap.add_argument("--obs", action="store_true",
                    help="open the OBS output dialog/server at launch (same as the OBS toolbar button)")
    ap.add_argument("--model", choices=sorted(MODELS), default=None,
                    help="panel to show: one, live3 or force (default: saved config, else one)")
    ap.add_argument("--direct", action="store_true",
                    help="reach the addin at <host>:6720 over the network for this launch (not saved)")
    ap.add_argument("--version", action="version", version="%s %s" % (APP_NAME, APP_VERSION))
    args = ap.parse_args(argv)

    cfg = load_config()
    model = args.model or os.environ.get("MPC_MODEL") or cfg.get("model") or "one"
    direct = bool(args.direct)          # this launch only; never saved to config.json
    if model != cfg.get("model"):
        cfg["model"] = model
        save_config(cfg)
    host = args.host or os.environ.get("MPC_HOST") or cfg.get("host")
    root = tk.Tk()
    root.withdraw()
    if not host:
        host = ask_host(root, "")
        if not host:
            try:
                root.destroy()
            except Exception:
                pass
            return 1
    if host != cfg.get("host"):
        cfg["host"] = host
        save_config(cfg)

    meta = _load_meta()
    conn = MPCConnection(host, args.user, direct=direct)
    try:
        info = connect_mpc(root, conn)
        if info is None:
            conn.close()
            try:
                root.destroy()
            except Exception:
                pass
            return 0
        buttons = conn.list_buttons()
        knobs = conn.list_knobs()
    except Exception as e:
        try:
            messagebox.showerror(APP_NAME,
                                 "Could not connect to %s:\n\n%s\n\n"
                                 "Check that the MPC is on, SSH is enabled, and mpc-addin-remote is loaded.\n"
                                 "(You can change the address by editing config.json next to the application "
                                 "or passing --host.)" % (host, e))
        except Exception:
            pass
        conn.close()
        try:
            root.destroy()
        except Exception:
            pass
        print("connect failed: %s" % e, file=sys.stderr)
        return 1
    root.deiconify()
    screen_source = args.screen or "addin"            # per launch: not saved as a default
    rs_password = ""
    if screen_source == "akai" and rscreen is not None:
        saved = cfg.get("rscreen_passwords", {})
        if host in saved:
            rs_password = saved[host]
        else:
            rs_password = ask_password(root, host)
            if rs_password is None:
                screen_source = "addin"
            elif messagebox.askyesno(APP_NAME, "Remember this Remote Screen password on this computer?\n\n"
                                     "It is stored as plain text in config.json next to the app.", default="no"):
                saved[host] = rs_password
                cfg["rscreen_passwords"] = saved
                save_config(cfg)
    app = App(root, conn, info, buttons, knobs, meta, model=model, screen_source=screen_source,
              rscreen_password=rs_password or "")
    if args.obs:
        root.after(250, app.open_obs)
    try:
        root.mainloop()
    finally:
        app.on_close()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
