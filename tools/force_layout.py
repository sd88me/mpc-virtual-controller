#!/usr/bin/env python3
"""Build devices/force/layout.json for the Akai Force.

Source: the top-panel picture in Akai's Force User Guide v3.9, p.356 (a raster image, 2159 px
wide, with numbered callouts drawn over the left-hand buttons). The picture was rendered at its
native ~300 dpi and measured with tools in ../docs/LIVE3_FORCE.md (white-run scans and region
labelling). The pad, launch, OLED and knob grids are fully regular, so they are given as origin +
pitch; the rest are the measured cap rectangles. All numbers below are pixels of that render.

Usage: force_layout.py [out.json]
"""
import json
import os
import sys

UNIT = 2.0                 # design units = render px / UNIT
PANEL = (17, 140, 2066, 2260)  # x0, y0, x1, y1 of the faceplate (top trimmed: the logo strip is left out)
M = 10.0


def X(v): return round((v - PANEL[0]) / UNIT + M, 1)
def Y(v): return round((v - PANEL[1]) / UNIT + M, 1)
def S(v): return round(v / UNIT, 1)
def rect(x0, y0, x1, y1): return [X(x0), Y(y0), S(x1 - x0), S(y1 - y0)]


PAD_X0, PAD_PITCH_X, PAD_W = 284.0, 192.4, 169.0
PAD_Y0, PAD_PITCH_Y, PAD_H = 1223.0, 105.85, 82.0


def wide(square):
    """The "Expand" arrangement (after sunskiefer's Force Expander): the two upper control blocks stacked
    at the left, the screen in the middle with the Q-Links and their displays under it, the pad section at
    the right. Caps keep their sizes."""
    lay = json.loads(json.dumps(square))
    pads, upper_left, upper_right = (1227.0, -317.0), (-14.0, 22.0), (-761.0, 400.0)

    def move(point, delta):
        point[0], point[1] = round(point[0] + delta[0], 1), round(point[1] + delta[1], 1)

    split_y, split_x = Y(PAD_Y0 - 400), X(900)
    for b in lay["buttons"]:
        x, y = b["rect"][:2]
        move(b["rect"], pads if y >= split_y else upper_left if x < split_x else upper_right)
    for item in lay["pads"] + lay["oleds"]:
        move(item["rect"], pads)
    for k in lay["knobs"]:
        move(k["center"], pads)
    move(lay["oled_strip"], pads)
    move(lay["volume"]["center"], upper_left)
    lay["dial"]["center"] = [130.0, 470.0]
    for key in ("rect", "cap"):
        move(lay["crossfader"][key], (-764.0, 405.0))
    lay["design"] = [2282.0, 790.0]
    lay["panel"] = [10.0, 10.0, 2262.0, 770.0]
    lay["screen"] = [270.0, 20.0, 960.0, 600.0]
    lay["bezel"] = [266.0, 16.0, 968.0, 608.0]

    # Q-Links and their displays go under the screen; what stays on the right is centred vertically
    knob_y, knob_pitch, mid = 745.0, 104.0, 750.0
    for b in lay["buttons"]:
        r = b["rect"]
        if b["name"] == "KNOBS":
            r[0], r[1] = 270.0, round(knob_y - r[3] / 2, 1)
        elif r[0] > 1240:
            r[1] = round(r[1] - 95, 1)
    for p in lay["pads"]:
        p["rect"][1] = round(p["rect"][1] - 95, 1)
    for i, (k, o) in enumerate(zip(lay["knobs"], lay["oleds"])):
        cx = mid + (i - 3.5) * knob_pitch
        k["center"] = [cx, knob_y]
        o["rect"] = [cx - 46.0, 657.5, 92.0, 23.0]
    lay["oled_strip"] = [326.0, 635.0, 848.0, 68.5]
    return lay


def main():
    out = sys.argv[1] if len(sys.argv) > 1 else "devices/force/layout.json"
    buttons = []

    def add(name, label, r, sub=None, style="light", cap_label=None):
        buttons.append({"name": name, "label": label, "sub": sub, "rect": rect(*r), "style": style,
                        "cap_label": cap_label})

    # top-left block: MENU, then 3 x 3 (PLAY STOP REC / UNDO LOAD SAVE / MATRIX CLIP MIXER)
    add("MENU", "MENU", (357, 194, 484, 273))
    cols = ((82, 205), (219, 342), (357, 484))
    rows = ((353, 437), (453, 538), (553, 638))
    grid = (("PLAY", "PLAY", None), ("STOP", "STOP", None), ("REC", "REC", None),
            ("UNDO", "UNDO", "REDO"), ("LOAD", "LOAD", None), ("SAVE", "SAVE", None),
            ("MATRIX", "MATRIX", None), ("CLIP", "CLIP", None), ("MIXER", "MIXER", None))
    for i, (name, label, sub) in enumerate(grid):
        (x0, x1), (y0, y1) = cols[i % 3], rows[i // 3]
        add(name, label, (x0, y0, x1, y1), sub=sub)
    add("NAVIGATE", "NAVIGATE", (82, 654, 205, 736))
    add("SHIFT", "SHIFT", (82, 755, 205, 836))
    add("LEFT", None, (218, 656, 287, 836), cap_label="<")
    add("UP", None, (292, 656, 406, 745), cap_label="\u25b2")
    add("DOWN", None, (292, 747, 406, 836), cap_label="\u25bc")
    add("RIGHT", None, (411, 656, 481, 836), cap_label=">")

    # top-right block: -/+ (one cap, two buttons), ASSIGN A/B, crossfader
    add("MINUS", None, (1670, 454, 1802, 537), cap_label="\u2212")
    add("PLUS", None, (1804, 454, 1936, 537), cap_label="+")
    add("ASSIGN-A", "ASSIGN A", (1670, 553, 1800, 638), sub="CLEAR")
    add("ASSIGN-B", "ASSIGN B", (1806, 553, 1936, 638), sub="CLEAR")
    buttons[-1]["sub_pos"] = buttons[-2]["sub_pos"] = "below"

    # left column beside the pads
    LX = (88, 234)
    add("KNOBS", "KNOBS", (LX[0], 1090, LX[1], 1178))
    for r, (name, label) in enumerate((("LAUNCH", "LAUNCH"), ("NOTE", "NOTE"), ("STEP-SEQ", "STEP SEQ"))):
        y0 = PAD_Y0 + r * PAD_PITCH_Y
        add(name, label, (LX[0], y0, LX[1], y0 + PAD_H), sub="CONFIG")
    for (y0, y1), (name, label) in zip(((1540, 1588), (1602, 1650), (1664, 1712), (1726, 1774)),
                                       (("SELECT", "SELECT"), ("EDIT", "EDIT"), ("COPY", "COPY"),
                                        ("DELETE", "DELETE"))):
        add(name, label, (LX[0], y0, LX[1], y1))
    add("ARP", "ARP", (LX[0], 1796, LX[1], 1858), sub="CONFIG")
    add("TAP-TEMPO", "TAP TEMPO", (LX[0], 1875, LX[1], 1937))
    for (y0, y1), (name, label) in zip(((1960, 2008), (2022, 2071), (2085, 2133), (2147, 2195)),
                                       (("MUTE", "MUTE"), ("SOLO", "SOLO"), ("ARM", "REC ARM"),
                                        ("CLIP-STOP", "CLIP STOP"))):
        add(name, label, (LX[0], y0, LX[1], y1))

    # right column: 8 scene launch buttons (rows of the pads), MASTER, STOP ALL
    for r in range(8):
        y0 = PAD_Y0 + r * PAD_PITCH_Y
        add("SCENE%d" % (r + 1), "LAUNCH", (1849, y0, 1998, y0 + PAD_H))
    add("MASTER", "MASTER", (1849, 2070, 1998, 2122))
    add("STOP-ALL", "STOP ALL", (1849, 2144, 1998, 2196))

    # track select (numbered caps under the pads) and track assign (black bars) rows
    assign_subs = ("QUANTIZE", "LENGTH", "DOUBLE", "CLEAR AUTOMATION", "METRONOME", "TC", "OCT\u2212", "OCT+")
    for c in range(8):
        x0 = PAD_X0 + c * PAD_PITCH_X
        add("TRACK%d" % (c + 1), str(c + 1), (x0, 2068, x0 + PAD_W, 2120))
        add("ASSIGN%d" % (c + 1), None, (x0 + 8, 2146, x0 + PAD_W - 8, 2196), style="dark",
            cap_label="", sub=assign_subs[c])
        buttons[-1]["sub_pos"] = "below"
        buttons[-2]["label_pos"] = "center"

    # 8 x 8 pads; row 0 = top row. Pad numbers follow the MPC software (1 = bottom-left)
    pads = []
    for row in range(8):
        for col in range(8):
            num = (7 - row) * 8 + col + 1
            x0 = PAD_X0 + col * PAD_PITCH_X
            y0 = PAD_Y0 + row * PAD_PITCH_Y
            pads.append({"name": "PAD%d" % num, "num": num, "rect": rect(x0, y0, x0 + PAD_W, y0 + PAD_H)})

    knobs, oleds = [], []
    for c in range(8):
        cx = PAD_X0 + c * PAD_PITCH_X + PAD_W / 2
        knobs.append({"name": "QLINK%d-TURN" % (c + 1), "touch": "QLINK%d" % (c + 1),
                      "center": [X(cx), Y(1130)], "r": S(52)})
        # display windows as wide as the knob spacing allows, at the OLEDs' 4:1 shape (the guide draws
        # 135 x 45 glass at x 302 + pitch, y 949), centred on the knob column and the strip
        cxo = PAD_X0 + c * PAD_PITCH_X + PAD_W / 2
        oleds.append({"rect": rect(cxo - 92, 966 - 23, cxo + 92, 966 + 23)})

    layout = {
        "model": "force",
        "title": "FORCE",
        "source": "Akai Force User Guide v3.9, p.356 (raster panel picture ~300 dpi), measured; "
                  "see tools/force_layout.py. 1 design unit = %g render px" % UNIT,
        "design": [X(PANEL[2]) + M, Y(PANEL[3]) + M],
        "panel": rect(*PANEL),
        # live picture as large as the space between the side blocks and above the OLED strip allows
        # (the guide's display is 886 x 558 at 599, 231)
        "screen": rect(500, 158, 1620, 858),
        "bezel": rect(497, 155, 1623, 861),
        "buttons": buttons,
        "pads": pads,
        "pad_grid": [8, 8],
        "knobs": knobs,
        "oleds": oleds,
        "oled_strip": rect(236, 898, 1848, 1035),
        "dial": {"name": "WHEEL", "center": [X(1805), Y(282)], "r": S(117)},
        "volume": {"center": [X(139), Y(230)], "r": S(58)},
        "crossfader": {"name": "CROSSFADER", "rect": rect(1635, 780, 1974, 800), "cap": rect(1641, 730, 1700, 847)},
    }
    with open(out, "w", encoding="utf-8") as f:
        json.dump(layout, f, indent=1)
    with open(os.path.join(os.path.dirname(out) or ".", "layout_wide.json"), "w", encoding="utf-8") as f:
        json.dump(wide(layout), f, indent=1)
    print("wrote %s: %d buttons, %d pads, %d knobs, design %s" % (out, len(buttons), len(pads), len(knobs),
                                                                 layout["design"]))


if __name__ == "__main__":
    main()
