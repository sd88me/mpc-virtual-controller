"""Offline checks for the MPC Live III and Force models (layouts in devices/<model>/)."""
import json
import os
import sys
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, ROOT)

import mpc_virtual_controller as m  # noqa: E402


def load_profile(model):
    names = {}
    with open(os.path.join(ROOT, "devices", model, "buttons.conf"), encoding="ascii") as f:
        for line in f:
            line = line.strip()
            if line and not line.startswith("#"):
                k, v = line.split("=", 1)
                names[k] = v.split()
    return names


def build(model):
    app = object.__new__(m.App)
    app.model = model
    app.layout_mode = "square"
    app.profile_path = None
    app.knob_names, app.touch_names = dict(m.KNOB_NAMES), dict(m.TOUCH_NAMES)
    app._build_model()
    return app


class DeviceModelTests(unittest.TestCase):
    EXPECT = {"live3": (60, 16, 4), "force": (60, 64, 8)}

    def test_counts(self):
        for model, (nb, np_, nk) in self.EXPECT.items():
            app = build(model)
            self.assertEqual((len(app.button_defs), len(app.pads), len(app.knob_centers)), (nb, np_, nk), model)
            self.assertEqual(len(app._knob_angles), nk)

    def test_every_control_is_in_the_profile(self):
        for model in self.EXPECT:
            prof = load_profile(model)
            app = build(model)
            for b in app.button_defs:
                self.assertIn(b["name"], prof, "%s %s" % (model, b["name"]))
            for p in app.pads:
                self.assertEqual(prof[p["name"]][1], "10", "%s %s" % (model, p["name"]))
            for i in range(len(app.knob_centers)):
                self.assertTrue(prof[app.knob_names[i]][0].startswith("cc"))
                self.assertEqual(prof[app.touch_names[i]][1], "1")
            self.assertEqual(prof["WHEEL"], ["cc100", "1"])

    def test_notes_match_hardware_captures(self):
        # captured by hand on the devices before Akai's SDK maps were published
        live3 = load_profile("live3")
        for name, note in (("SET", 10), ("EDIT", 12), ("MIXER", 33), ("SHIFT", 49), ("SAVE", 50), ("MAIN", 52),
                           ("REC", 73), ("OVERDUB", 80), ("PLAY", 82), ("SEQ1", 92), ("SEQ16", 107),
                           ("ARRANGE", 112), ("NOTE", 114), ("COPY", 122), ("MENU", 123), ("PAD1", 37),
                           ("PAD4", 82), ("QLINK1", 84)):
            self.assertEqual(int(live3[name][0]), note, name)
        force = load_profile("force")
        for name, note in (("KNOBS", 1), ("MENU", 2), ("MATRIX", 3), ("NOTE", 4), ("CLIP", 9), ("MIXER", 11),
                           ("SAVE", 36), ("EDIT", 37), ("UP", 112), ("RIGHT", 115), ("LAUNCH", 116),
                           ("MUTE", 91), ("ARM", 93), ("COPY", 122)):
            self.assertEqual(int(force[name][0]), note, name)
        # pads: top row 54..61, bottom-right 117 (Force capture), PAD1 = bottom-left
        self.assertEqual(force["PAD57"], ["54", "10"])
        self.assertEqual(force["PAD8"], ["117", "10"])

    def test_hit_test(self):
        app = build("live3")
        x, y, w, h = app.button_rects["PLAY"]
        self.assertEqual(app._hit_test(x + w / 2, y + h / 2)[1]["name"], "PLAY")
        x, y, w, h = app.button_rects["PAD1"]
        self.assertEqual(app._hit_test(x + w / 2, y + h / 2)[1]["num"], 1)
        sx, sy, sw, sh = app.screen_rect
        self.assertEqual(app._hit_test(sx + 5, sy + 5)[0], "screen")
        self.assertAlmostEqual(sw / sh, 1280 / 800, places=2)
        cx, cy = app.knob_centers[0]
        self.assertEqual(app._hit_test(cx, cy), ("knob", 0))
        f = build("force")
        self.assertAlmostEqual(f.screen_rect[2] / f.screen_rect[3], 1280 / 800, places=1)
        x, y, w, h = f.button_rects["PAD64"]
        self.assertLess(y, f.button_rects["PAD1"][1])        # pad 64 is in the top row

    def test_force_wide_layout(self):
        square, wide = build("force"), object.__new__(m.App)
        wide.__dict__.update(square.__dict__)
        wide.layout_mode = "wide"
        wide._build_model()
        self.assertEqual(sorted(wide.button_rects), sorted(square.button_rects))
        rects = list(wide.button_rects.values()) + [wide.screen_rect]
        for i, (x, y, w, h) in enumerate(rects):
            self.assertTrue(x >= 0 and y >= 0 and x + w <= wide.design_w and y + h <= wide.design_h)
            for X, Y, W, H in rects[i + 1:]:
                self.assertFalse(x < X + W and X < x + w and y < Y + H and Y < y + h, (x, y, X, Y))
        self.assertAlmostEqual(wide.screen_rect[2] / wide.screen_rect[3], 1.6)
        self.assertTrue(m._has_wide_layout("force"))
        self.assertFalse(m._has_wide_layout("live3"))

    def test_physical_input_mapping(self):
        app = object.__new__(m.App)
        app.model = "live3"
        app.layout_mode = "square"
        app.profile_path = os.path.join(ROOT, "devices", "live3", "buttons.conf")
        app.knob_names, app.touch_names = dict(m.KNOB_NAMES), dict(m.TOUCH_NAMES)
        app._scale = 0          # no canvas: drawing is skipped
        app._build_model()
        app._dial_angle = 0.0
        app.trail_enabled = app.trail_hardware = True
        trails = []
        app._trigger_hardware_trail = lambda name, fast=False, now=None: trails.append(name)
        app._apply_input([[0x90, 82, 127], [0x99, 37, 100]])        # PLAY down, PAD1 hit (channel 10)
        self.assertEqual(trails, ["PLAY", "PAD1"])
        app._apply_input([[0x80, 82, 0], [0x99, 37, 0]])            # releases draw nothing
        self.assertEqual(trails, ["PLAY", "PAD1"])
        app._apply_input([[0xB0, 16, 2], [0xB0, 100, 0x7F]])         # QLINK1 +2, wheel -1
        self.assertEqual(app._knob_angles[0], 10.0)
        self.assertEqual(app._dial_angle, 348.0)
        self.assertEqual(trails[-2:], ["QLINK1-TURN", "WHEEL"])
        app.trail_hardware = False
        app._apply_input([[0x90, 82, 127]])
        self.assertEqual(len(trails), 4)                              # hardware trail switched off

    def _polling_app(self, model, routes):
        app = build(model)
        app._closing = False
        app._scale = 0
        app._dial_angle = 0.0
        app.trail_enabled = app.trail_hardware = False
        posted, statuses = [], []
        app.post = lambda fn: posted.append(fn)
        app.set_status = lambda text, error=False: statuses.append((text, error))

        class Conn:
            calls = []

            def get(self, path, timeout=5.0):
                Conn.calls.append(path)
                route = path.split("?")[0]
                if route not in routes:
                    raise RuntimeError("HTTP 404: no such route")
                return json.dumps(routes[route])
        app.conn = Conn()
        return app, posted, statuses, Conn.calls

    def test_device_polling_applies_lights(self):
        leds = {"serial": 5, "model": 88, "input_messages": 3,
                "cc": {"1:86": 3, "1:49": 1, "1:90": 3, "1:57": 127},
                "rgb": {"0": [127, 0, 0], "1": [0, 127, 0], "64": [0, 0, 127]}}
        routes = {"/leds": leds, "/input": {"events": [[0x90, 82, 127]], "pos": 7, "lost": False}}
        app, posted, statuses, calls = self._polling_app("live3", routes)
        st = {"leds": None, "oled": None, "pos": None, "input": True, "oleds": False}
        self.assertEqual(app._poll_device_state(st), 0.12)
        self.assertEqual(st["pos"], 7)
        for fn in posted:
            fn()
        self.assertEqual(app.dev_button_leds["PLAY"], 3)                 # PLAY's LED is CC 86 on the Live III
        self.assertEqual(app.dev_button_leds["SHIFT"], 1)
        self.assertEqual(app.pad_zones["PAD1"][0], m.led7((127, 0, 0)))   # pad 1, first zone
        self.assertEqual(app.pad_zones["PAD1"][1], m.led7((0, 127, 0)))
        self.assertIsNone(app.pad_zones["PAD1"][2])
        self.assertEqual(app.seq_colours["SEQ1"], m.led7((0, 0, 127)))   # step 1 = colour id 64
        self.assertEqual(app.qlink_dot_values[:2], [3, 0])
        self.assertEqual(app.strip_light_values[0], 127)
        # the next round asks only for what is new, and an unchanged serial posts nothing
        posted.clear()
        app._poll_device_state(st)
        self.assertIn("/input?since=7", calls)
        self.assertEqual(len(posted), 1)                                   # the input events only
        self.assertEqual(statuses, [])

    def test_device_polling_without_panel_routes(self):
        app, posted, statuses, calls = self._polling_app("force", {})
        st = {"leds": None, "oled": None, "pos": None, "input": True, "oleds": True}
        self.assertIsNone(app._poll_device_state(st))                      # stops: an addin without the routes
        self.assertFalse(st["input"] or st["oleds"])
        for fn in posted:
            fn()
        self.assertTrue(statuses and statuses[-1][1] and "mpc-addin-remote" in statuses[-1][0])
        self.assertFalse(app.panel_routes)

    def test_profile_missing(self):
        app = build("live3")
        app.profile_path = os.path.join(ROOT, "devices", "live3", "buttons.conf")
        prof = load_profile("live3")
        app.buttons = [n for n, v in prof.items() if not v[0].startswith("cc")]
        app.knobs = [n for n, v in prof.items() if v[0].startswith("cc")]
        self.assertEqual(app.profile_missing(), [])                      # everything uploaded
        app.buttons = ["SHIFT", "PLAY", "PAD1"]                           # e.g. only the addin's built-in names
        missing = app.profile_missing()
        self.assertIn("LOCATE", missing)
        self.assertNotIn("PLAY", missing)
        force = load_profile("force")                                     # a Force profile on a Live III
        app.buttons, app.knobs = list(force), []
        self.assertIn("SEQ1", app.profile_missing())

    def test_pad_image_cache_is_bounded(self):
        if not m.HAVE_PIL:
            self.skipTest("Pillow is not installed")
        m._ZONE_CACHE.clear()
        for v in range(600):                                  # Force-style pads (one LED zone), many colours
            m.pad_zone_image([(v % 256, 0, 0)], None, 20, 10)
        self.assertLessEqual(len(m._ZONE_CACHE), 401)
        for v in range(600):                                  # Live III four-zone pads
            m.pad_zone_image([(0, v % 256, 0)] * 4, 1, 20, 20)
        self.assertLessEqual(len(m._ZONE_CACHE), 401)

    def test_nothing_overlaps(self):
        for model in self.EXPECT:
            app = build(model)
            rects = [(b["name"], (b["x"], b["y"], b["w"], b["h"])) for b in app.button_defs]
            rects += [(p["name"], p["rect"]) for p in app.pads]
            for i, (na, a) in enumerate(rects):
                for nb, b in rects[i + 1:]:
                    overlap = (a[0] < b[0] + b[2] - 0.5 and b[0] < a[0] + a[2] - 0.5 and
                               a[1] < b[1] + b[3] - 0.5 and b[1] < a[1] + a[3] - 0.5)
                    self.assertFalse(overlap, "%s: %s overlaps %s" % (model, na, nb))


if __name__ == "__main__":
    unittest.main()
