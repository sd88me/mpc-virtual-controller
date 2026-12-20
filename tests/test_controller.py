"""Automated tests for the MPC Virtual Controller (no MPC or display required).

Run:  python -m unittest discover -s tests -v
"""
import io
import os
import queue
import socket
import socketserver
import struct
import sys
import tempfile
import threading
import time
import types
import unittest
import urllib.error
import urllib.request
from unittest import mock

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, ROOT)

import mpc_virtual_controller as m


class DummyApp:
    """Bare object using App methods that do not need Tk."""
    pass


def make_app():
    app = DummyApp()
    app.layout_mode = "square"
    app.pad_colors = {}
    app.button_leds = {}
    app.button_defs = []
    app.button_rects = {}
    app.led_names = {}
    app._logs = []
    app._build_model = lambda: m.App._build_model(app)
    app._build_model_wide = lambda add_btn: m.App._build_model_wide(app, add_btn)
    app._build_led_names = lambda: m.App._build_led_names(app)
    app._set_qlink_bank = lambda bank: app._logs.append(("bank", bank))
    app._save_pad_colors = lambda: app._logs.append("save_pads")
    app._layout_pads = lambda: app._logs.append("layout_pads")
    app._save_button_leds = lambda: app._logs.append("save_leds")
    app._layout_button_leds = lambda: app._logs.append("layout_leds")
    app._build_led_names()
    return app


def usbmidi_packet(cin, b1, b2, b3):
    return bytes([(1 << 4) | (cin & 0x0F), b1, b2, b3])


def pad_message(pid0, r, g, b):
    """One pad-colour SysEx F0 47 7F 56 65 00 04 <id> <r> <g> <b> F7 as USB-MIDI."""
    msg = bytes([0xF0, 0x47, 0x7F, 0x56, 0x65, 0x00, 0x04, pid0, r, g, b, 0xF7])
    return (usbmidi_packet(4, msg[0], msg[1], msg[2]) +
            usbmidi_packet(4, msg[3], msg[4], msg[5]) +
            usbmidi_packet(4, msg[6], msg[7], msg[8]) +
            usbmidi_packet(7, msg[9], msg[10], msg[11]))


class _ScreenStreamServer(socketserver.ThreadingTCPServer):
    allow_reuse_address = True
    daemon_threads = True


class _ScreenStreamHandler(socketserver.StreamRequestHandler):
    """Minimal fake add-in /stream endpoint: one multipart PNG frame, then hold."""

    def handle(self):
        srv = self.server
        req = self.rfile.readline().decode("latin1").strip()
        while True:
            line = self.rfile.readline()
            if not line or line in (b"\r\n", b"\n"):
                break
        parts = req.split()
        path = parts[1] if len(parts) >= 2 else ""
        with srv.lock:
            srv.paths.append(path)
            srv.count += 1
            n = srv.count
        self.wfile.write(b"HTTP/1.1 200 OK\r\n"
                         b"Content-Type: multipart/x-mixed-replace; boundary=mpcframe\r\n"
                         b"Connection: close\r\n\r\n")
        self.wfile.write(b"--mpcframe\r\nContent-Type: image/png\r\n"
                         b"Content-Length: %d\r\n\r\n" % len(srv.frame))
        self.wfile.write(srv.frame + b"\r\n")
        self.wfile.flush()
        if srv.close_after_first and n == 1:
            return
        self.connection.settimeout(0.05)
        while not srv.stop_event.is_set():
            try:
                if self.connection.recv(1) == b"":
                    return
            except socket.timeout:
                continue
            except OSError:
                return


def _make_screen_server(frame=b"frame", close_after_first=False):
    srv = _ScreenStreamServer(("127.0.0.1", 0), _ScreenStreamHandler)
    srv.paths = []
    srv.lock = threading.Lock()
    srv.count = 0
    srv.frame = frame
    srv.close_after_first = close_after_first
    srv.stop_event = threading.Event()
    thread = threading.Thread(target=srv.serve_forever, kwargs={"poll_interval": 0.02}, daemon=True)
    thread.start()
    return srv, thread


def _make_screen_app(port, frames, statuses):
    app = DummyApp()
    app.conn = types.SimpleNamespace(local_port=port)
    app._closing = False
    app._screen_resp = None
    app._screen_gen = 0
    app.screen_fast = False
    app._latest_frame_data = None
    app.post = lambda fn: fn()
    app.set_status = lambda text, error=False: statuses.append((text, error))
    app.screen_notices = []
    app._set_screen_notice = lambda title, detail="", error=False: app.screen_notices.append((title, detail, error))
    app._clear_screen_notice = lambda: None
    app._accept_screen_frame = lambda data: frames.append(data)
    app._screen_stream_params = lambda: m.App._screen_stream_params(app)
    app._close_screen_stream = lambda: m.App._close_screen_stream(app)
    app._sync_big_screen_button = lambda: None
    app.set_screen_fast = lambda enabled: m.App.set_screen_fast(app, enabled)
    return app


def _stop_screen_test(app, thread, srv, srv_thread):
    app._closing = True
    app._close_screen_stream()
    if thread is not None:
        thread.join(3)
    srv.stop_event.set()
    srv.shutdown()
    srv.server_close()
    srv_thread.join(2)


class UsbMidiParsingTests(unittest.TestCase):
    def test_pad_message_single(self):
        state = {"sysex": bytearray()}
        data = pad_message(1, 19, 19, 0)           # pad 2, yellow
        ev = m.App._usbmidi_events(data, state)
        self.assertEqual(ev, [("pads", [(2, 19, 19, 0)])])

    def test_four_pad_messages_in_one_urb(self):
        # 64-byte URB with 4 pad messages (the text usbmon API truncated 32 bytes).
        state = {"sysex": bytearray()}
        data = (pad_message(1, 19, 19, 0) +       # pad 2
                pad_message(3, 19, 19, 0) +       # pad 4
                pad_message(6, 19, 0, 0) +        # pad 7
                pad_message(13, 0, 0, 0))         # pad 14
        ev = m.App._usbmidi_events(data, state)
        ids = [p[0] for e in ev if e[0] == "pads" for p in e[1]]
        self.assertEqual(ids, [2, 4, 7, 14])
        self.assertEqual(state["sysex"], bytearray())

    def test_binary_line_four_pad_urb(self):
        # Reproduce a usbmon_reader binary line: S 3 1 2 -115 64 <hex>
        state = {"sysex": bytearray()}
        data = pad_message(1, 19, 19, 0) + pad_message(3, 19, 19, 0) + pad_message(6, 19, 19, 0) + pad_message(13, 19, 19, 0)
        line = "S 3 1 2 -115 64 " + data.hex()
        ev = m.App._usbmon_binary_line(line, state)
        ids = [p[0] for e in ev if e[0] == "pads" for p in e[1]]
        self.assertEqual(ids, [2, 4, 7, 14])

    def test_sysex_split_across_urbs(self):
        # A pad message split over two usbmon lines (state persists).
        state = {"sysex": bytearray()}
        data = pad_message(14, 19, 19, 0)         # pad 15
        ev1 = m.App._usbmidi_events(data[:8], state)
        ev2 = m.App._usbmidi_events(data[8:], state)
        self.assertEqual(ev1, [])
        self.assertEqual(ev2, [("pads", [(15, 19, 19, 0)])])

    def test_inbound_sysex_heartbeat_ignored(self):
        # The panel's periodic SysEx heartbeat has no button/knob message in it.
        state = {"sysex": bytearray()}
        line = "C 3 129 2 0 20 14f0477f1456530014050630145e6a0115f70000"
        self.assertEqual(m.App._usbmon_binary_line(line, state), [])

    def test_inbound_hardware_button_and_knob_events(self):
        # Note on (channel 1), Q-Link CC 19, and pad 1 on channel 10.
        data = bytes.fromhex("0990247f" + "0bb01301" + "0999257f")
        self.assertEqual(m.App._usbmidi_input_events(data), [
            ("note", 36, 1, 127), ("cc", 19, 1, 1), ("note", 37, 10, 127)])
        line = "C 3 129 2 0 12 " + data.hex()
        self.assertEqual(m.App._usbmon_binary_line(line, {}), [
            ("hw", "note", 36, 1, 127), ("hw", "cc", 19, 1, 1), ("hw", "note", 37, 10, 127)])

    def test_profile_maps_hardware_messages(self):
        app = DummyApp()
        m.App._build_led_names(app)
        self.assertEqual(app.hw_msg_map[("note", 37, 10)], "PAD-1")
        self.assertEqual(app.hw_msg_map[("cc", 19, 1)], "QLINK1")
        self.assertEqual(app.led_names[0], "QLINK-BANK")

    def test_usbmon_pad_update_only_queues_changed(self):
        app = DummyApp()
        app.pad_colors = {1: (0, 0, 0), 2: (0, 0, 0)}
        app._set_qlink_bank = lambda bank: None
        app._update_pads = lambda changed=None: None
        calls = []
        app._queue_pad_color = lambda pid, rgb: calls.append((pid, rgb))
        m.App._handle_usbmon_events(app, [("pads", [(1, 127, 0, 0), (2, 0, 0, 0)])])
        self.assertEqual(calls[0], (1, (255, 0, 0)))
        self.assertEqual(calls[1], (2, (0, 0, 0)))

    def test_pad_flash_holds_minimum_visible_time(self):
        class FakeRoot:
            def __init__(self):
                self.jobs = []

            def after(self, ms, fn):
                self.jobs.append((ms, fn))
                return len(self.jobs)

        app = DummyApp()
        app.pad_colors = {1: (0, 0, 0)}
        app.PAD_MIN_SHOW = m.App.PAD_MIN_SHOW
        app._pad_pending = {}
        app._pad_drawn_at = {}
        app._pad_pump_jobs = {}
        app.root = FakeRoot()
        updates = []
        saves = []
        app._update_pads = lambda changed: updates.append(set(changed))
        app._schedule_save_pad_colors = lambda: saves.append(1)
        for name in ("_queue_pad_color", "_pump_pad", "_pump_pad_job"):
            setattr(app, name, types.MethodType(getattr(m.App, name), app))

        # Flash on, then immediately back off in the same USB batch.
        m.App._queue_pad_color(app, 1, (255, 0, 0))
        self.assertEqual(app.pad_colors[1], (255, 0, 0))
        self.assertEqual(len(updates), 1)
        m.App._queue_pad_color(app, 1, (0, 0, 0))
        self.assertEqual(app.pad_colors[1], (255, 0, 0))   # held visible
        self.assertEqual(len(updates), 1)
        self.assertTrue(app.root.jobs)
        # Once the minimum hold elapses, the off state is drawn.
        app._pad_drawn_at[1] -= 0.10
        app._pump_pad_job(1)
        self.assertEqual(app.pad_colors[1], (0, 0, 0))
        self.assertEqual(len(updates), 2)

    def test_usb_trail_suppresses_late_listener_copy(self):
        app = DummyApp()
        app._local_action_times = {}
        app._hw_fast_last = {}
        app._hw_trail_last = {}
        app._trail_point_for_control = lambda name: (100, 100)
        app._is_recent_local_action = lambda name: False
        trails = []
        app._add_trail = lambda x, y, kind: trails.append((x, y, kind))
        m.App._trigger_hardware_trail(app, "PAD-1", fast=True)
        m.App._trigger_hardware_trail(app, "PAD-1", fast=False)
        self.assertEqual(trails, [(100, 100, "hardware")])

    def test_heartbeat_sysex_ignored(self):
        state = {"sysex": bytearray()}
        data = bytes.fromhex("04f047000456520004040630075e6af7")
        self.assertEqual(m.App._usbmidi_events(data, state), [])
        self.assertEqual(state["sysex"], bytearray())

    def test_bank_cc_events(self):
        state = {"sysex": bytearray()}
        # CC 0x5A=90 val 3 then 0x5B=91 val 3
        data = bytes.fromhex("1bb05a031bb05b03")
        ev = m.App._usbmidi_events(data, state)
        self.assertIn(("bank", 1), ev)
        self.assertIn(("bank", 2), ev)
        self.assertIn(("cc", 90, 3), ev)
        self.assertIn(("cc", 91, 3), ev)

    def test_button_led_cc_event(self):
        state = {"sysex": bytearray()}
        # CC 40 (16 LEVELS) value 4, CC 35 (PAD-BANK-A) value 3
        ev = m.App._usbmidi_events(bytes.fromhex("1bb028041bb02303"), state)
        self.assertEqual(ev, [("cc", 40, 4), ("cc", 35, 3)])

    def test_zero_value_bank_cc_not_bank(self):
        state = {"sysex": bytearray()}
        ev = m.App._usbmidi_events(bytes.fromhex("1bb05a00"), state)
        self.assertNotIn(("bank", 1), ev)


class ColourAndNameTests(unittest.TestCase):
    def test_pad_rgb_bright(self):
        self.assertEqual(m.pad_rgb_bright((38, 38, 0), peak=38), (255, 255, 0))
        self.assertEqual(m.pad_rgb_bright((38, 0, 0), peak=38), (255, 0, 0))
        self.assertEqual(m.pad_rgb_bright((0, 0, 0), peak=38), (0, 0, 0))
        self.assertEqual(m.pad_rgb_bright((10, 40, 20), peak=40), (64, 255, 128))
        # Dim and bright states of the same hue stay visibly different (pad note flashes).
        self.assertEqual(m.pad_rgb_bright((8, 8, 0), peak=18), (113, 113, 0))
        self.assertEqual(m.pad_rgb_bright((18, 18, 0), peak=18), (255, 255, 0))
        self.assertEqual(m.pad_rgb_bright((19, 19, 0), peak=38), (128, 128, 0))
        self.assertNotEqual(m.pad_rgb_bright((8, 8, 0), peak=18),
                            m.pad_rgb_bright((18, 18, 0), peak=18))

    def test_pad_peak_tracks_brightest_state(self):
        old = m._PAD_PEAK
        try:
            m.pad_reset_peak()
            self.assertFalse(m.pad_note_peak((8, 8, 0)))
            self.assertTrue(m.pad_note_peak((38, 0, 0)))
            self.assertFalse(m.pad_note_peak((19, 19, 0)))
            self.assertEqual(m._PAD_PEAK, 38.0)
        finally:
            m._PAD_PEAK = old

    def test_led_colour_values(self):
        self.assertIsNone(m.led_colour(0))
        self.assertIsNone(m.led_colour(1))
        self.assertEqual(m.led_colour(2), (156, 42, 38))      # second colour dim: red
        self.assertEqual(m.led_colour(3), (255, 252, 242))    # first colour full: white
        self.assertEqual(m.led_colour(4), (255, 72, 58))      # second colour full: red
        # pad-bank buttons are red too: chosen bank bright, others dim
        self.assertEqual(m.led_colour(4, "PAD-BANK-A"), (255, 72, 58))
        self.assertEqual(m.led_colour(2, "PAD-BANK-B"), (156, 42, 38))

    def test_led_names_from_profile(self):
        app = make_app()
        expect = {40: "SIXTEEN-LEVELS", 11: "NOTE-REPEAT", 127: "PAD-PERFORM",
                  116: "CHANNEL-MIXER", 35: "PAD-BANK-A", 36: "PAD-BANK-B",
                  37: "PAD-BANK-C", 38: "PAD-BANK-D", 52: "MAIN", 50: "BROWSE",
                  123: "MENU", 49: "SHIFT", 73: "RECORD", 80: "OVERDUB",
                  81: "STOP", 82: "PLAY", 83: "PLAY-START", 53: "TAP-TEMPO",
                  67: "UNDO", 42: "NEXT-SEQ", 43: "TRACK-MUTE", 41: "STEP-SEQ",
                  12: "TIMING-CORRECT", 125: "SAMPLER", 6: "SAMPLE-EDIT",
                  2: "PROGRAM-EDIT"}
        for cc, name in expect.items():
            self.assertEqual(app.led_names.get(cc), name, "CC %d" % cc)
        # relative-encoder cc entries must not be treated as LED note CCs
        self.assertNotIn(19, app.led_names)
        self.assertNotIn(16, app.led_names)


class DiscoveryAndAddinTests(unittest.TestCase):
    def test_parse_addin_result(self):
        self.assertEqual(m.parse_addin_result("running\n"), ("running", ""))
        self.assertEqual(m.parse_addin_result("loaded\n"), ("loaded", ""))
        self.assertEqual(m.parse_addin_result("busy 600\n"), ("busy", "600"))
        self.assertEqual(m.parse_addin_result("noaddin\n"), ("noaddin", ""))
        self.assertEqual(m.parse_addin_result("failed\njournal line\n"), ("failed", "journal line"))
        self.assertEqual(m.parse_addin_result("", "permission denied", 255), ("sshfail", "permission denied"))

    def test_addin_script_has_forced_and_fresh_modes(self):
        fresh = m.addin_load_script(False)
        forced = m.addin_load_script(True)
        self.assertIn("busy $G", fresh)
        self.assertNotIn("busy $G", forced)
        self.assertIn("$A/remote/mpc_remote_addin.so", forced)
        self.assertIn(":1A40 00000000:0000 0A", forced)
        self.assertIn("systemctl restart acvs", forced)
        self.assertIn("99-mpc-virtual-controller-addins.conf", forced)
        # HAKAI: remote add-in first, hakai_driver.so filtered out of the preload
        self.assertIn("*hakai_driver.so*", forced)
        self.assertIn('CL="$A/remote/mpc_remote_addin.so${HKF:+:$HKF}"', forced)
        self.assertIn("zzz-mpc-virtual-controller-addins.conf", forced)

    def test_check_or_load_addin_uses_ssh(self):
        fake = types.SimpleNamespace(stdout="running\n", stderr="", returncode=0)
        with mock.patch.object(m.subprocess, "run", return_value=fake) as run:
            self.assertEqual(m.check_or_load_addin("mpc.local", "root", force=False), ("running", ""))
            argv = run.call_args[0][0]
            self.assertEqual(argv[0], "ssh")
            self.assertIn("root@mpc.local", argv)

    def test_discover_mpcs_scans_and_probes(self):
        class Closable:
            def __enter__(self): return self
            def __exit__(self, *a): return False

        def fake_connect(addr, timeout=0.25):
            if addr[0] == "10.9.8.7":
                return Closable()
            raise OSError("closed")

        with mock.patch.object(m, "_local_ipv4_prefixes", return_value=["10.9.8"]), \
             mock.patch.object(m.socket, "create_connection", side_effect=fake_connect), \
             mock.patch.object(m, "_probe_mpc_host", side_effect=lambda h: (h, "mpc-one") if h == "10.9.8.7" else None):
            self.assertEqual(m.discover_mpcs(), [("10.9.8.7", "mpc-one")])

    def test_trail_color_validation(self):
        self.assertEqual(m._trail_color("#AbCdEf", "#000000"), "#abcdef")
        self.assertEqual(m._trail_color("red", "#2fd8ff"), "#2fd8ff")
        self.assertEqual(m._trail_color(None, "#ffffff"), "#ffffff")
        self.assertIn("colorblind", m.SKINS)
        self.assertIn("colorblind", m.SKIN_ORDER)

    def test_screen_stream_params_fast_mode(self):
        app = DummyApp()
        app.screen_fast = False
        self.assertEqual(m.App._screen_stream_params(app), (0 if m.HAVE_PIL else 1, 8))
        app.screen_fast = True
        self.assertEqual(m.App._screen_stream_params(app), (1, 30))

    def test_screen_cap_warning(self):
        warn, text = m.screen_cap_warning({"max_fps": 10})
        self.assertTrue(warn)
        self.assertIn("max_fps=10", text)
        self.assertIn("mpc_remote_addin.conf", text)
        self.assertIn("restart the MPC", text)
        warn, text = m.screen_cap_warning({"max_fps": 30})
        self.assertFalse(warn)
        self.assertIn("max_fps=30", text)
        warn, text = m.screen_cap_warning({"max_fps": "60"})
        self.assertFalse(warn)
        self.assertIn("max_fps=60", text)
        warn, text = m.screen_cap_warning({})
        self.assertTrue(warn)
        self.assertIn("does not report max_fps", text)
        self.assertIn("max_fps=30", text)

    def test_screen_loop_reconnects_after_stream_error(self):
        srv, srv_thread = _make_screen_server(frame=b"one", close_after_first=True)
        frames, statuses = [], []
        app = _make_screen_app(srv.server_address[1], frames, statuses)
        th = threading.Thread(target=m.App._screen_loop, args=(app,), daemon=True)
        try:
            th.start()
            deadline = time.monotonic() + 5.0
            while time.monotonic() < deadline and len(frames) < 2:
                time.sleep(0.02)
            self.assertEqual(frames[:2], [b"one", b"one"])
            expected = "/stream?half=%d&fps=%d" % (0 if m.HAVE_PIL else 1, m.SCREEN_FULL_FPS)
            self.assertGreaterEqual(len(srv.paths), 2)
            self.assertEqual(srv.paths[:2], [expected, expected])
            self.assertTrue(any(err and "retrying" in text for text, err in statuses), statuses)
            self.assertTrue(any(title == "Screen stream closed" and err and "Retrying" in detail
                                for title, detail, err in app.screen_notices), app.screen_notices)
        finally:
            _stop_screen_test(app, th, srv, srv_thread)

    def test_screen_loop_switches_mode_live(self):
        srv, srv_thread = _make_screen_server(frame=b"png", close_after_first=False)
        frames, statuses, saved = [], [], {}
        app = _make_screen_app(srv.server_address[1], frames, statuses)
        th = None
        try:
            with mock.patch.object(m, "load_config", return_value={}), \
                 mock.patch.object(m, "save_config", side_effect=lambda c: saved.update(c)):
                th = threading.Thread(target=m.App._screen_loop, args=(app,), daemon=True)
                th.start()
                deadline = time.monotonic() + 4.0
                while time.monotonic() < deadline and not frames:
                    time.sleep(0.02)
                self.assertEqual(frames[:1], [b"png"])
                half0 = 0 if m.HAVE_PIL else 1
                self.assertEqual(srv.paths[0], "/stream?half=%d&fps=%d" % (half0, m.SCREEN_FULL_FPS))
                app.set_screen_fast(True)
                deadline = time.monotonic() + 4.0
                while time.monotonic() < deadline and (len(frames) < 2 or len(srv.paths) < 2):
                    time.sleep(0.02)
                self.assertGreaterEqual(len(frames), 2)
                self.assertEqual(srv.paths[:2], ["/stream?half=%d&fps=%d" % (half0, m.SCREEN_FULL_FPS),
                                                 "/stream?half=1&fps=%d" % m.SCREEN_FAST_FPS])
                self.assertEqual(saved.get("screen_fast"), True)
                self.assertIn(("Live screen: fast 640x400", False), statuses)
                self.assertIn(("Switching screen stream...", "", False), app.screen_notices)
        finally:
            _stop_screen_test(app, th, srv, srv_thread)

    def test_link_audio_pick_channel(self):
        pick = m.LinkAudioReceiver.pick_channel
        self.assertEqual(pick([("a", "Other", "Main"), ("b", "Akai MPC", "MPC Main")]), "b")
        self.assertEqual(pick([("a", "Other", "Other"), ("b", "Someone", "MPC Main")]), "b")
        self.assertEqual(pick([("a", "Someone", "Synth")]), "a")
        self.assertEqual(pick([]), "")
        self.assertTrue(m.linkaudio_helper_source() is None or os.path.exists(m.linkaudio_helper_source()))
        self.assertIsNotNone(m.linkaudio_remote_helper_path())
        self.assertTrue(os.path.exists(m.linkaudio_remote_helper_path()))

    def test_waveout_device_listing_and_resolve(self):
        devs = m.list_waveout_devices()
        self.assertIsInstance(devs, list)
        self.assertTrue(all(isinstance(x, str) and x for x in devs))
        with mock.patch.object(m, "list_waveout_devices", return_value=["Out A", "Out B"]):
            self.assertEqual(m.resolve_waveout_device(""), m.WAVE_MAPPER)
            self.assertEqual(m.resolve_waveout_device("Out A"), 0)
            self.assertEqual(m.resolve_waveout_device("Out B"), 1)
            self.assertEqual(m.resolve_waveout_device("Missing device"), m.WAVE_MAPPER)

    def test_asio_devices_and_labels(self):
        devs = m.list_asio_devices()
        self.assertIsInstance(devs, list)
        self.assertTrue(all(isinstance(x, tuple) and len(x) == 2 for x in devs))
        with mock.patch.object(m, "list_asio_devices",
                               return_value=[("Mock ASIO", "{1234}"), ("Other", "{5678}")]):
            self.assertEqual(m.resolve_asio_device("Mock ASIO"), "{1234}")
            self.assertEqual(m.resolve_asio_device("Other"), "{5678}")
            self.assertEqual(m.resolve_asio_device("Missing"), "")
            self.assertEqual(m.resolve_asio_device(""), "")
        self.assertEqual(m.audio_device_label(""), "the Windows default output")
        self.assertEqual(m.audio_device_label("Out A"), "Out A")
        self.assertEqual(m.audio_device_label("asio:UMC ASIO Driver"), "ASIO UMC ASIO Driver")
        self.assertIsNotNone(m.asio_helper_path())

    def test_asio_stream_missing_driver(self):
        with mock.patch.object(m, "list_asio_devices", return_value=[]):
            s = m._AsioStream("No Such ASIO")
            self.assertFalse(s._start(44100))
            self.assertIn("not found", s.error)
            s.close()
        with mock.patch.object(m, "list_asio_devices",
                               return_value=[("No Such ASIO", "{00000000-0000-0000-0000-000000000000}")]), \
             mock.patch.object(m, "asio_helper_path", return_value=None):
            s2 = m._AsioStream("No Such ASIO")
            self.assertFalse(s2._start(44100))
            self.assertIn("helper", s2.error)
            s2.close()

    def test_desktop_audio_player_device_switch(self):
        class FakeReceiver:
            def __init__(self):
                self.subs = 0
                self.queues = []
            def subscribe(self):
                self.subs += 1
                q = queue.Queue()
                self.queues.append(q)
                return q
            def unsubscribe(self, q):
                self.subs -= 1
        fr = FakeReceiver()
        p = m.DesktopAudioPlayer(fr, "Out B")
        try:
            self.assertEqual(p.status()["device"], "Out B")
            self.assertEqual(m._WinWaveStream("Out A").device, "Out A")
            p.enable()
            self.assertEqual(fr.subs, 1)
            p.set_device("Out A")
            self.assertEqual(p.status()["device"], "Out A")
            self.assertTrue(p.status()["enabled"])
            self.assertEqual(fr.subs, 1)
            p.set_device("Out A")
            self.assertEqual(fr.subs, 1)
        finally:
            p.close()
        self.assertEqual(fr.subs, 0)

    def test_link_audio_relay_auto_reconnect(self):
        class FakeProc:
            def __init__(self, alive=True):
                self.alive = alive
                self.terminated = False
            def poll(self):
                return None if self.alive else 1
            def terminate(self):
                self.alive = False
                self.terminated = True
            def kill(self):
                self.alive = False

        r = m.LinkAudioReceiver(remote_host="mpc")
        r._read_status = lambda p: None
        r._read_audio = lambda p: None
        sent = []
        r._send = lambda p, line: sent.append((p, line))

        # Healthy remote relay: no relaunch.
        healthy = FakeProc(True)
        r.via, r._proc = "remote", healthy
        r.peers, r._channels = 1, [("id", "Akai MPC", "MPC Main")]
        with mock.patch.object(r, "_launch_remote_receiver") as launch:
            r._supervise_relay()
            launch.assert_not_called()

        # Dead remote relay: relaunch, reset state, quit old handle.
        dead = FakeProc(False)
        new = FakeProc(True)
        r.via, r._proc = "remote", dead
        r.peers, r._channels = 1, [("id", "Akai MPC", "MPC Main")]
        r.source, r.rate, r.nch = "Akai MPC - MPC Main", 44100, 2
        r.remote_error, r._fallback_retry_at = "old error", 0.0
        r._retry_delay = r.REMOTE_RETRY_MIN
        with mock.patch.object(r, "_launch_remote_receiver", return_value=new):
            r._supervise_relay()
        self.assertIs(r._proc, new)
        self.assertEqual(r.via, "remote")
        self.assertEqual((r.peers, r._channels, r.source, r.rate, r.nch), (0, [], "", 0, 0))
        self.assertEqual(r.remote_error, "")
        self.assertEqual(sent, [(dead, "quit")])

        # Failed relaunch: keep old handle and back off (2 s, then 4 s).
        r._proc = FakeProc(False)
        r._fallback_retry_at = 0.0
        r._retry_delay = 2.0
        before = time.monotonic()
        with mock.patch.object(r, "_launch_remote_receiver", return_value=None):
            r._supervise_relay()
            self.assertGreaterEqual(r._fallback_retry_at - before, 1.9)
            self.assertEqual(r._retry_delay, 4.0)
            r._supervise_relay()
        self.assertIsNotNone(r._proc)

        # Dead local helper: restart once, then wait for the local retry delay.
        r2 = m.LinkAudioReceiver(remote_host="mpc")
        r2.via, r2._proc = "local", FakeProc(False)
        r2._local_retry_at = 0.0
        with mock.patch.object(r2, "_ensure_started_locked") as ensure:
            r2._supervise_relay()
            ensure.assert_called_once()
            r2._supervise_relay()
            self.assertEqual(ensure.call_count, 1)
        r._stop = r2._stop = True

    def test_audio_status_reconnecting_remote_relay(self):
        app = DummyApp()
        app.audio_player = types.SimpleNamespace(
            status=lambda: {"enabled": True, "playing": False, "error": None})
        app.audio = types.SimpleNamespace(
            status=lambda: {"running": False, "via": "remote",
                            "remote_error": "MPC LINK AUDIO is not running"})
        text = m.App._audio_status_text(app)
        self.assertIn("Reconnecting", text)
        self.assertIn("MPC LINK AUDIO is not running", text)
        badge, color = m.App._audio_badge(app)
        self.assertIn("reconnecting", badge)
        self.assertEqual(color, m.ACCENT)

    def test_parse_button_listen(self):
        text = ("3 message(s) from the device's controls in 1000 ms:\n"
                "ch1 note  52 down vel 127  = MAIN\n"
                "ch1 cc  19 value   1  = QLINK1\n"
                "ch1 note  53 up   vel   0  = QLINK-BANK\n")
        self.assertEqual(m.App._parse_button_listen(text), [
            ("note", 52, "down", 127, "MAIN"),
            ("cc", 19, "value", 1, "QLINK1"),
            ("note", 53, "up", 0, "QLINK-BANK"),
        ])

    def test_obs_server_page_and_stream(self):
        try:
            from PIL import Image
        except Exception:
            self.skipTest("Pillow not installed")
        buf = io.BytesIO()
        Image.new("RGB", (32, 20), (200, 20, 20)).save(buf, "PNG")
        png = buf.getvalue()

        jpeg_buf = io.BytesIO()
        Image.new("RGB", (32, 20), (200, 20, 20)).save(jpeg_buf, "JPEG")
        jpeg = jpeg_buf.getvalue()

        class Source:
            _closing = False
            def __init__(self):
                self._cond = threading.Condition()
                self._seq = 1
                self._png = png
            def _obs_wait(self, last, timeout=1.0):
                with self._cond:
                    if self._seq == last:
                        self._cond.wait(timeout)
                    return self._seq, self._png
            def _obs_controller_jpeg(self):
                return jpeg

        src = Source()
        srv = m.make_obs_server(src, 0)
        port = srv.server_address[1]
        threading.Thread(target=srv.serve_forever, kwargs={"poll_interval": 0.05}, daemon=True).start()
        try:
            html = urllib.request.urlopen("http://127.0.0.1:%d/obs" % port, timeout=5).read().decode()
            self.assertIn("/stream", html)
            self.assertIn("/linkaudio.js", html)
            js = urllib.request.urlopen("http://127.0.0.1:%d/linkaudio.js" % port, timeout=5).read().decode()
            self.assertIn("MPCAudio", js)
            html_screen = urllib.request.urlopen("http://127.0.0.1:%d/obs?view=screen" % port, timeout=5).read().decode()
            self.assertIn("/stream?view=screen", html_screen)
            resp = urllib.request.urlopen("http://127.0.0.1:%d/stream?view=screen" % port, timeout=5)
            self.assertEqual(resp.headers.get_content_type(), "multipart/x-mixed-replace")
            self.assertIn("mpcframe", resp.headers.get("Content-Type", ""))
            head = resp.read(200)
            self.assertTrue(head.startswith(b"--mpcframe"))
            self.assertIn(b"Content-Type: image/jpeg", head)
            resp.close()
            # controller view streams the window JPEG
            resp2 = urllib.request.urlopen("http://127.0.0.1:%d/stream" % port, timeout=5)
            head2 = resp2.read(200)
            self.assertTrue(head2.startswith(b"--mpcframe"))
            self.assertIn(b"Content-Type: image/jpeg", head2)
            resp2.close()
        finally:
            src._closing = True
            srv.shutdown()
            srv.server_close()


class LayoutAndStateTests(unittest.TestCase):
    def test_square_layout_geometry(self):
        app = make_app()
        m.App._build_model(app)
        self.assertEqual((app.design_w, app.design_h), (1000, 968))
        self.assertEqual(len(app.pads), 16)
        self.assertEqual(len(app.button_defs), 31)
        sx, sy, sw, sh = app.screen_rect
        self.assertAlmostEqual(sw / sh, 1.6, places=2)
        self.assertGreater(sw, 600)   # enlarged into the bezel borders
        for b in app.button_defs:
            self.assertGreater(b["w"], 0); self.assertGreater(b["h"], 0)
            self.assertGreaterEqual(b["x"], 0); self.assertGreaterEqual(b["y"], 0)
            self.assertLessEqual(b["x"] + b["w"], app.design_w)
            self.assertLessEqual(b["y"] + b["h"], app.design_h)
        for p in app.pads:
            x, y, w, h = p["rect"]
            self.assertGreaterEqual(x, 0); self.assertGreaterEqual(y, 0)
            self.assertLessEqual(x + w, app.design_w)
            self.assertLessEqual(y + h, app.design_h)

    def test_wide_layout_geometry(self):
        app = make_app()
        app.layout_mode = "wide"
        m.App._build_model(app)
        self.assertEqual((app.design_w, app.design_h), (2000, 840))
        self.assertEqual(len(app.pads), 16)
        self.assertEqual(len(app.button_defs), 31)
        sx, sy, sw, sh = app.screen_rect
        self.assertAlmostEqual(sw / sh, 1.6, places=2)
        self.assertGreaterEqual(sw, 1000)
        # knobs are a horizontal row in the right zone (to the right of the screen)
        ys = [cy for cx, cy in app.knob_centers]
        xs = [cx for cx, cy in app.knob_centers]
        self.assertEqual(len(set(round(y, 3) for y in ys)), 1)
        self.assertEqual(len(set(xs)), 4)
        self.assertGreater(min(xs) - app.knob_r, sx + sw)
        # every button lies inside the panel
        for b in app.button_defs:
            self.assertGreaterEqual(b["x"], 0); self.assertGreaterEqual(b["y"], 0)
            self.assertLessEqual(b["x"] + b["w"], app.design_w)
            self.assertLessEqual(b["y"] + b["h"], app.design_h)
        # no control overlaps the screen area
        for b in app.button_defs:
            x, y, w, h = b["x"], b["y"], b["w"], b["h"]
            self.assertFalse(x < sx + sw and x + w > sx and y < sy + sh and y + h > sy,
                             "button %s overlaps screen" % b["name"])

    def test_apply_state_dump(self):
        app = make_app()
        m.App._build_model(app)
        m.App._apply_state_dump(app, "L 40 4\nL 90 3\nP 14 0 0 0\nP 15 19 0 0\n")
        self.assertEqual(app.button_leds.get("SIXTEEN-LEVELS"), 4)
        self.assertEqual(app.pad_colors.get(14), (0, 0, 0))
        self.assertEqual(app.pad_colors.get(15), (38, 0, 0))
        self.assertIn(("bank", 1), app._logs)
        self.assertIn("save_pads", app._logs)
        self.assertIn("layout_pads", app._logs)
        self.assertIn("save_leds", app._logs)
        self.assertIn("layout_leds", app._logs)

    def test_apply_state_dump_invalid_lines_ignored(self):
        app = make_app()
        m.App._build_model(app)
        m.App._apply_state_dump(app, "garbage\nL x y\nP 99 1 2 3\nL 40 3\n")
        self.assertEqual(app.button_leds.get("SIXTEEN-LEVELS"), 3)

    def test_config_roundtrip(self):
        old = m.CONFIG_PATH
        fd, path = tempfile.mkstemp(suffix=".json")
        os.close(fd)
        os.unlink(path)
        try:
            m.CONFIG_PATH = path
            self.assertEqual(m.load_config(), {})
            m.save_config({"host": "mpc.local", "skin": "blue", "layout": "wide"})
            self.assertEqual(m.load_config()["host"], "mpc.local")
            self.assertEqual(m.load_config()["skin"], "blue")
        finally:
            m.CONFIG_PATH = old
            try: os.unlink(path)
            except OSError: pass

    def test_hask_no_legacy_brand_in_sources(self):
        # Guard against accidental re-branding / personal data in public files.
        bad = ["HAKAI", "Hakai", "morgandiogohunter", "192.168.1."]
        files = []
        for base in ("", "previews"):
            for name in os.listdir(os.path.join(ROOT, base)):
                p = os.path.join(ROOT, base, name)
                if os.path.isfile(p):
                    files.append(p)
        for p in files:
            if os.path.basename(p) in ("LICENSE", "README.md", "THIRD_PARTY.txt"):
                continue  # reviewed docs may describe removed names
            try:
                with open(p, "rb") as _f:
                    txt = _f.read().decode("utf-8", "ignore")
            except OSError:
                continue
            for s in bad:
                self.assertNotIn(s, txt, "%s in %s" % (s, os.path.basename(p)))


class AudioAndToolbarTests(unittest.TestCase):
    def test_wave_stream_parses_stereo_record(self):
        class FakeStream(m._WinWaveStream):
            def __init__(self):
                super().__init__()
                self.written = []

            def _open(self, nch, rate):
                self.handle = 1
                self.nch, self.rate = nch, rate
                self.target = max(nch * 2 * 32, int(rate * nch * 2 * 0.04))
                self.target -= self.target % (nch * 2)
                self.buffer.clear()

            def _write_chunk(self, chunk, stop):
                self.written.append(chunk)
                self.chunks += 1

            def close(self):
                self.handle = None
                self.buffer.clear()

        st = FakeStream()
        rate, nch, frames = 48000, 2, 2048
        payload = struct.pack("<%dh" % (frames * nch), *([0] * (frames * nch)))
        hdr = b"LA" + bytes([nch, 0]) + struct.pack("<H", frames) + b"\0\0" + struct.pack("<II", rate, 1)
        st.feed_record(hdr + payload, threading.Event())
        self.assertEqual((st.rate, st.nch), (48000, 2))
        self.assertGreaterEqual(st.chunks, 1)
        self.assertEqual(st.written[0], payload[:st.target])

    def test_desktop_audio_player_subscribes_and_stops(self):
        class FakeReceiver:
            def __init__(self):
                self.q = queue.Queue()
                self.subs = 0

            def subscribe(self):
                self.subs += 1
                return self.q

            def unsubscribe(self, q):
                self.subs -= 1

        fr = FakeReceiver()
        p = m.DesktopAudioPlayer(fr)
        try:
            p.enable()
            self.assertTrue(p.status()["enabled"])
            self.assertEqual(fr.subs, 1)
            p.set_enabled(False)
            p.close()
            self.assertFalse(p.status()["enabled"])
            self.assertEqual(fr.subs, 0)
        finally:
            p.close()

    def test_desktop_audio_player_trims_stale_backlog(self):
        p = m.DesktopAudioPlayer(None)
        q = queue.Queue(maxsize=256)
        for i in range(100):
            q.put(i)
        p._trim_backlog(q, 2.7)
        self.assertLessEqual(q.qsize(), 6)
        self.assertEqual(q.get_nowait(), 95)     # oldest dropped, newest kept
        self.assertEqual(p._trimmed, 1)
        # A normal short queue is left alone.
        q2 = queue.Queue(maxsize=256)
        for i in range(4):
            q2.put(i)
        p._trim_backlog(q2, 2.7)
        self.assertEqual(q2.qsize(), 4)
        self.assertEqual(p._trimmed, 1)

    def test_trail_animation_restarts_big_and_collapses(self):
        class FakeCanvas:
            def __init__(self):
                self.items = {}
                self.next_id = 1
                self.deleted = []

            def create_oval(self, *coords, **kw):
                i = self.next_id
                self.next_id += 1
                self.items[i] = dict(kw, coords=coords, state=kw.get("state", "normal"))
                return i

            def tag_raise(self, tag):
                pass

            def coords(self, i, *coords):
                self.items[i]["coords"] = coords

            def itemconfigure(self, i, **kw):
                self.items[i].update(kw)

            def delete(self, tag):
                self.deleted.append(tag)

        class FakeRoot:
            def after(self, ms, fn):
                return 1

        class Dummy:
            pass

        app = Dummy()
        app.trail_enabled = True
        app.trail_screen = True
        app.trail_controls = True
        app.trail_hardware = True
        app.trail_colors = dict(m.DEFAULT_TRAIL_COLORS)
        app._trail_last = None
        app._trail_seq = 0
        app._trail_anims = []
        app._trail_tick_job = None
        app._closing = False
        app._scale = 1.0
        app.canvas = FakeCanvas()
        app.root = FakeRoot()
        app._trail_sync_delay_ms = lambda: 0.0
        app._spawn_trail = types.MethodType(m.App._spawn_trail, app)

        m.App._add_trail(app, 100, 100, "hardware")
        self.assertEqual(len(app._trail_anims), 1)
        ring1 = app._trail_anims[0]["ring"]
        start_box = app.canvas.items[ring1]["coords"]
        start_w = start_box[2] - start_box[0]
        self.assertGreater(start_w, 40)

        # A new press on the same spot after the 40 ms dedupe restarts at full size.
        app._trail_last = (time.monotonic() - 0.1, 100, 100, "hardware")
        m.App._add_trail(app, 100, 100, "hardware")
        self.assertEqual(len(app._trail_anims), 2)
        ring2 = app._trail_anims[1]["ring"]
        box2 = app.canvas.items[ring2]["coords"]
        self.assertAlmostEqual(box2[2] - box2[0], start_w)

        now = time.monotonic()
        for a in app._trail_anims:
            a["t0"] = now - 0.30
        m.App._trail_tick(app)
        mid_box = app.canvas.items[ring1]["coords"]
        mid_w = mid_box[2] - mid_box[0]
        self.assertLess(mid_w, start_w)
        self.assertGreater(mid_w, 0)
        self.assertEqual(len(app._trail_anims), 2)

        for a in app._trail_anims:
            a["t0"] = now - 0.70
        m.App._trail_tick(app)
        self.assertEqual(app._trail_anims, [])
        self.assertEqual(len(app.canvas.deleted), 2)

    def test_trail_sync_schedules_mark_for_audio_latency(self):
        class FakeCanvas:
            def __init__(self):
                self.next_id = 1

            def create_oval(self, *coords, **kw):
                i = self.next_id
                self.next_id += 1
                return i

            def tag_raise(self, tag):
                pass

        class FakeRoot:
            def __init__(self):
                self.calls = []

            def after(self, ms, fn):
                self.calls.append((ms, fn))
                return len(self.calls)

        class Dummy:
            pass

        app = Dummy()
        app.trail_enabled = True
        app.trail_screen = True
        app.trail_controls = True
        app.trail_hardware = True
        app.trail_colors = dict(m.DEFAULT_TRAIL_COLORS)
        app._trail_last = None
        app._trail_seq = 0
        app._trail_anims = []
        app._trail_tick_job = None
        app._closing = False
        app._scale = 1.0
        app.canvas = FakeCanvas()
        app.root = FakeRoot()
        app._trail_sync_delay_ms = lambda: 80.0
        app._spawn_trail = types.MethodType(m.App._spawn_trail, app)

        m.App._add_trail(app, 100, 100, "hardware")
        self.assertEqual(app._trail_anims, [])
        self.assertEqual(app.root.calls[0][0], 80)
        app.root.calls[0][1]()
        self.assertEqual(len(app._trail_anims), 1)

    def test_macros_roundtrip(self):
        old = m.MACROS_PATH
        fd, path = tempfile.mkstemp(suffix=".json")
        os.close(fd)
        os.unlink(path)
        try:
            m.MACROS_PATH = path
            macros = [{"name": "Intro", "loop": True, "steps": [
                {"type": "button", "name": "PAD-1", "hold": 60, "delay": 0},
                {"type": "turn", "name": "QLINK1", "steps": 3, "delay": 25}]}]
            m.save_macros(macros)
            self.assertEqual(m.load_macros(), macros)
        finally:
            m.MACROS_PATH = old
            try: os.unlink(path)
            except OSError: pass

    def test_macro_record_merges_quick_turns(self):
        app = DummyApp()
        app.macros = [{"name": "M", "loop": False, "steps": []}]
        app._macro_recording = 0
        app._macro_record_last_t = 0.0
        app._macro_ui_call = lambda: None
        m.App._macro_record_step(app, {"type": "turn", "name": "QLINK1", "steps": 1})
        app._macro_record_last_t = time.monotonic() - 0.05
        m.App._macro_record_step(app, {"type": "turn", "name": "QLINK1", "steps": 2})
        steps = app.macros[0]["steps"]
        self.assertEqual(len(steps), 1)
        self.assertEqual(steps[0]["steps"], 3)
        self.assertEqual(steps[0]["delay"], 0)
        app._macro_record_last_t = time.monotonic() - 0.08
        m.App._macro_record_step(app, {"type": "button", "name": "PAD-1", "hold": 60})
        self.assertEqual(len(app.macros[0]["steps"]), 2)
        self.assertEqual(app.macros[0]["steps"][1]["type"], "button")
        self.assertGreaterEqual(app.macros[0]["steps"][1]["delay"], 30)

    def test_macro_run_steps(self):
        class FakeConn:
            def __init__(self):
                self.calls = []
            def button(self, name, hold=None, action=None):
                self.calls.append(("button", name, hold, action))
            def turn(self, name, steps):
                self.calls.append(("turn", name, steps))
            def dial(self, delta):
                self.calls.append(("dial", delta))
            def touch_down(self, x, y):
                self.calls.append(("touch_down", x, y))
            def touch_move(self, x, y):
                self.calls.append(("touch_move", x, y))
            def touch_up(self):
                self.calls.append(("touch_up",))

        app = DummyApp()
        app.conn = FakeConn()
        app.available = {"PAD-1", "QLINK1-TOUCH"}
        marked = []
        app._mark_local_action = lambda *names: marked.extend(names)
        run = lambda st: m.App._macro_run_step(app, st)
        run({"type": "button", "name": "PAD-1", "hold": 80})
        run({"type": "button_down", "name": "PAD-1"})
        run({"type": "button_up", "name": "PAD-1"})
        run({"type": "turn", "name": "QLINK1", "steps": 70})
        run({"type": "dial", "delta": 70})
        run({"type": "touch_down", "x": 10, "y": 20})
        run({"type": "touch_move", "x": 11, "y": 21})
        run({"type": "touch_up"})
        self.assertEqual(app.conn.calls, [
            ("button", "PAD-1", 80, None),
            ("button", "PAD-1", None, "down"),
            ("button", "PAD-1", None, "up"),
            ("button", "QLINK1-TOUCH", None, "down"),
            ("turn", "QLINK1", 64), ("turn", "QLINK1", 6),
            ("button", "QLINK1-TOUCH", None, "up"),
            ("dial", 63), ("dial", 7),
            ("touch_down", 10, 20), ("touch_move", 11, 21), ("touch_up",),
        ])

    def test_expander_button_label_tracks_layout(self):
        class FakeButton:
            def __init__(self):
                self.text = ""
                self.latched = None

            def set_text(self, text):
                self.text = text

            def set_latched(self, latched):
                self.latched = latched

        app = DummyApp()
        app.expander_btn = FakeButton()
        app.layout_mode = "square"
        m.App._sync_expander_label(app)
        self.assertEqual(app.expander_btn.text, "Expand: Off")
        self.assertFalse(app.expander_btn.latched)
        app.layout_mode = "wide"
        m.App._sync_expander_label(app)
        self.assertEqual(app.expander_btn.text, "Expand: On")
        self.assertTrue(app.expander_btn.latched)

    def test_big_screen_button_hidden_in_fast_screen_mode(self):
        class FakeButton:
            def __init__(self):
                self.manager = "pack"
                self.calls = []

            def winfo_manager(self):
                return self.manager

            def pack(self, **kw):
                self.manager = "pack"
                self.calls.append(kw)

            def pack_forget(self):
                self.manager = ""
                self.calls.append("forget")

        app = DummyApp()
        app.expander_btn = object()
        app.big_screen_btn = FakeButton()
        app.screen_fast = True
        m.App._sync_big_screen_button(app)
        self.assertEqual(app.big_screen_btn.manager, "")
        app.screen_fast = False
        m.App._sync_big_screen_button(app)
        self.assertEqual(app.big_screen_btn.manager, "pack")
        self.assertIs(app.big_screen_btn.calls[-1].get("after"), app.expander_btn)
        # already visible: no needless repack
        n = len(app.big_screen_btn.calls)
        m.App._sync_big_screen_button(app)
        self.assertEqual(len(app.big_screen_btn.calls), n)


class DeviceToolbarTests(unittest.TestCase):
    class FakeButton:
        def __init__(self, manager="pack"):
            self.manager = manager
            self.calls = []

        def winfo_manager(self):
            return self.manager

        def pack(self, **kw):
            self.manager = "pack"
            self.calls.append(kw)

        def pack_forget(self):
            self.manager = ""
            self.calls.append("forget")

    def test_expander_hidden_for_live3_shown_for_force(self):
        app = DummyApp()
        app.model = "live3"
        app.expander_btn = self.FakeButton("pack")
        m.App._sync_expander_button(app)
        self.assertEqual(app.expander_btn.manager, "")
        app.model = "force"
        m.App._sync_expander_button(app)
        self.assertEqual(app.expander_btn.manager, "pack")
        # back on MPC One: restored right after Full screen
        app.model = "one"
        fs = object()
        app._fullscreen_btn = fs
        app.expander_btn.manager = ""
        m.App._sync_expander_button(app)
        self.assertEqual(app.expander_btn.manager, "pack")
        self.assertIs(app.expander_btn.calls[-1].get("after"), fs)

    def test_big_screen_visible_with_remote_screen_despite_fast_setting(self):
        app = DummyApp()
        app.model = "one"
        app.rs = object()                       # Remote Screen (--screen akai) always sends full frames
        app.screen_fast = True
        app.big_screen_btn = self.FakeButton("")
        app.expander_btn = self.FakeButton("pack")
        m.App._sync_big_screen_button(app)
        self.assertEqual(app.big_screen_btn.manager, "pack")

    def test_set_screen_fast_ignored_while_remote_screen_active(self):
        app = DummyApp()
        app.rs = object()
        app.screen_fast = False
        statuses = []
        app.set_status = lambda text, error=False: statuses.append((text, error))
        with mock.patch.object(m, "save_config") as save:
            m.App.set_screen_fast(app, True)
        self.assertFalse(app.screen_fast)
        save.assert_not_called()
        self.assertIn("Remote Screen", statuses[-1][0])

    def test_big_screen_follows_fullscreen_when_expander_hidden(self):
        app = DummyApp()
        app.model = "live3"
        app.expander_btn = self.FakeButton("")
        app._fullscreen_btn = object()
        app.big_screen_btn = self.FakeButton("")
        app.screen_fast = False
        m.App._sync_big_screen_button(app)
        self.assertEqual(app.big_screen_btn.manager, "pack")
        self.assertIs(app.big_screen_btn.calls[-1].get("after"), app._fullscreen_btn)
        app.screen_fast = True
        m.App._sync_big_screen_button(app)
        self.assertEqual(app.big_screen_btn.manager, "")


class ScreenNoticeTests(unittest.TestCase):
    class FakeCanvas:
        def __init__(self):
            self.items = []
            self.deleted = []
            self.raised = []

        def delete(self, tag=None):
            self.deleted.append(tag)
            self.items.clear()

        def create_rectangle(self, *a, **kw):
            self.items.append(("rect", a, kw))

        def create_text(self, *a, **kw):
            self.items.append(("text", a, kw))

        def tag_raise(self, tag):
            self.raised.append(tag)

    def _app(self):
        app = DummyApp()
        app.canvas = self.FakeCanvas()
        app._scale = 1.0
        app._px = lambda x, y: (x, y)
        app.screen_rect = (10.0, 20.0, 100.0, 50.0)
        app._screen_notice = None
        app._draw_screen_notice = lambda: m.App._draw_screen_notice(app)
        app._set_screen_notice = lambda title, detail="", error=False: m.App._set_screen_notice(
            app, title, detail, error=error)
        app._clear_screen_notice = lambda: m.App._clear_screen_notice(app)
        return app

    def test_stream_error_messages(self):
        self.assertEqual(m.screen_stream_error_notice(EOFError("screen stream closed"))[0],
                         "Screen stream closed")
        self.assertEqual(m.screen_stream_error_notice(EOFError("short screen frame"))[0],
                         "Incomplete screen frame")
        title, detail = m.screen_stream_error_notice(EOFError("HTTP 404"))
        self.assertEqual(title, "Screen stream unavailable")
        self.assertIn("Retrying", detail)

    def test_notice_drawn_on_virtual_screen_and_cleared(self):
        app = self._app()
        m.App._set_screen_notice(app, "Screen stream closed", "The MPC closed the screen stream.\nRetrying...",
                                 error=True)
        self.assertEqual(app._screen_notice[0], "Screen stream closed")
        texts = [kw["text"] for kind, a, kw in app.canvas.items if kind == "text"]
        self.assertIn("Screen stream closed", texts)
        self.assertTrue(any("Retrying" in t for t in texts))
        self.assertEqual(app.canvas.raised, ["screen_notice"])
        rect = [kw for kind, a, kw in app.canvas.items if kind == "rect"][0]
        self.assertEqual(rect["fill"], "#101116")
        m.App._clear_screen_notice(app)
        self.assertIsNone(app._screen_notice)
        self.assertEqual(app.canvas.items, [])
        self.assertIn("screen_notice", app.canvas.deleted)

    @unittest.skipUnless(m.HAVE_PIL, "Pillow is not installed")
    def test_valid_frame_clears_notice(self):
        app = self._app()
        app._closing = False
        app._latest_frame_data = b"png"
        cleared = []
        app._clear_screen_notice = lambda: cleared.append(True)
        app._detect_qlink_bank = lambda im: None
        app._update_screen_photo = lambda: None
        app._update_big_screen = lambda im: None
        app._set_screen_notice = lambda *a, **kw: cleared.append(("notice", a))
        from PIL import Image
        buf = io.BytesIO()
        Image.new("RGB", (4, 4), (1, 2, 3)).save(buf, "PNG")
        app._latest_frame_data = buf.getvalue()
        m.App._apply_latest_frame(app)
        self.assertEqual(cleared, [True])


class DirectConnectionTests(unittest.TestCase):
    class FakeOpener:
        def __init__(self):
            self.mode = "ok"
            self.body = b'{"name": "MPC Remote"}'

        def open(self, req, timeout=None):
            if self.mode == "fail":
                raise urllib.error.URLError("connection refused")
            if self.mode == "http404":
                raise urllib.error.HTTPError(req.full_url, 404, "Not Found", {}, io.BytesIO(b""))
            outer = self

            class Resp:
                def __enter__(self_inner):
                    return self_inner

                def __exit__(self_inner, *a):
                    return False

                def read(self_inner):
                    return outer.body

            return Resp()

    def test_direct_alive_follows_probe_and_requests(self):
        c = m.MPCConnection("10.0.0.5", direct=True)
        fake = self.FakeOpener()
        c._opener = fake
        self.assertFalse(c.alive())                    # not connected yet
        info = c.connect()
        self.assertEqual(info["name"], "MPC Remote")
        self.assertTrue(c.alive())
        self.assertTrue(c.probe())
        # a failed probe marks the link down; a successful request brings it back
        fake.mode = "fail"
        self.assertFalse(c.probe())
        self.assertFalse(c.alive())
        with self.assertRaises(RuntimeError):
            c.get("/info")
        fake.mode = "ok"
        self.assertEqual(c.get("/info"), '{"name": "MPC Remote"}')
        self.assertTrue(c.alive())
        # an HTTP error still means the add-in answered
        fake.mode = "http404"
        self.assertTrue(c.probe())
        self.assertTrue(c.alive())
        c.close()
        self.assertFalse(c.alive())

    def test_direct_failed_connect_marks_link_down(self):
        c = m.MPCConnection("10.0.0.5", direct=True)
        fake = self.FakeOpener()
        fake.mode = "fail"
        c._opener = fake
        with self.assertRaises(RuntimeError):
            c.connect()
        self.assertFalse(c.alive())
        self.assertIsNone(c.local_port)

    def test_direct_is_launch_only_not_saved(self):
        saved = []
        cfg = {"host": "10.0.0.5", "model": "one"}

        class FakeTk:
            def withdraw(self):
                pass

            def destroy(self):
                pass

        seen = {}

        def fake_conn(host, user, direct=False):
            seen.update(host=host, user=user, direct=direct)
            return mock.MagicMock()

        with mock.patch.object(m, "load_config", return_value=dict(cfg)), \
             mock.patch.object(m, "save_config", side_effect=lambda c: saved.append(dict(c))), \
             mock.patch.object(m.tk, "Tk", return_value=FakeTk()), \
             mock.patch.object(m, "MPCConnection", side_effect=fake_conn), \
             mock.patch.object(m, "connect_mpc", return_value=None), \
             mock.patch.object(m, "_load_meta", return_value={}):
            rc = m.main(["--direct"])
        self.assertEqual(rc, 0)
        self.assertTrue(seen["direct"])
        for c in saved:
            self.assertNotIn("direct", c)


if __name__ == "__main__":
    unittest.main()
