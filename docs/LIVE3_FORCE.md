# MPC Live III and Force panels

The app can show three panels: the MPC One (unchanged, the default), the **MPC Live III** and the
**Akai Force**.

```
python mpc_virtual_controller.py --model live3 --host <mpc-address>
python mpc_virtual_controller.py --model force --host <force-address>
```

On first connect the app checks whether the MPC Remote add-in knows the model's buttons and offers
to upload `devices/<model>/buttons.conf` (over SSH, replacing `/data/mpc-addins/remote/buttons.conf`).
It asks again after switching models, because the add-in then has the other model's profile.
Diagnostics > Upload profile does the same by hand.

### `--direct` (optional)

`--direct` talks to the add-in at `<host>:6720` with **plain HTTP over the network** instead of
through the SSH tunnel. It only works when the add-in is set to `bind=0.0.0.0`, and the add-in has
no login: anyone on that network can then see and drive the MPC. Use it on a trusted network only;
without `--direct` the app keeps the add-in on the MPC's loopback and tunnels it over SSH as before.
Uploading a profile still uses SSH either way.

`--direct` applies to that launch only and is never saved in `config.json`. While connected directly,
the link dot follows real reachability: a failed request turns it red, and a background `/info` probe
every couple of seconds turns it green again when the add-in answers (an HTTP error from an older
add-in without `/info` still counts as answering).

The Force has a second, wide layout on the toolbar `Expand` button (`devices/force/layout_wide.json`,
written by `tools/force_layout.py`): controls at the left, the screen in the middle with the Q-Links under it, pads at the right,
following the arrangement of sunskiefer's Force Expander. The Live III has a single layout: `Expand` is
hidden and a saved `layout: wide` is ignored.
They also work with `--screen akai` (see `docs/REMOTE_SCREEN.md`); lights, displays
and the crossfader still come from the add-in routes above.

## How the panels are made

Upstream draws the MPC One from coordinates measured by hand on Akai's top-panel diagram. The new
models are generated:

| | MPC Live III | Force |
| --- | --- | --- |
| Layout | `devices/live3/layout.json`, from `tools/extract_live3_layout.py <user guide PDF>`: the guide's panel drawing is vector art; the tool redraws only the panel path (no callouts), renders it at 600 dpi and labels the enclosed regions, so every cap, pad, knob, LED and the screen get measured positions | `devices/force/layout.json`, from `tools/force_layout.py`: measured on the guide's raster panel picture; the pad, launch, display and knob grids are origin + pitch |
| Button profile | `devices/live3/buttons.conf` | `devices/force/buttons.conf` |
| Light map | `devices/live3/leds.json` | `devices/force/leds.json` |

Profiles and light maps come from `tools/gen_profiles.py <mpc-sdk checkout>`, using the
controller-mode MIDI maps in Akai's MPC SDK (github.com/inmusic-software/mpc-sdk, MIT).
`tests/test_devices.py` checks them against notes captured by hand on both devices. The user guides
are not part of this repository; only the measured numbers are.

The look follows the hardware: black caps with their printing (name top left, Shift function in
red, step numbers above and step functions below the step row), screen enlarged to fill the bezel,
the Live III's speaker left out. Skins work as before; `cream` is the Live III retro colourway.

## Lights, displays and hardware presses

The Live III's kernel has no usbmon, so the MPC One's LED reader cannot work there. For both new
models the app polls the add-in instead:

| Route | Used for |
| --- | --- |
| `/leds` | pad colours (Live III: four LEDs per pad, Force: the whole pad), Live III step colours, Force track select/assign colours, lit button names, Live III Q-Link bank dots and touch-strip lights |
| `/oleds` | the Force's 8 Q-Link displays |
| `/input` | physical presses and turns: the click trail's hardware layer (Settings > Click trail), knobs and the data wheel spin |
| `/set` | dragging the Force crossfader (CC 32) and the Live III touch strip (CC 33/34, 14-bit) |

These routes are in **jacob-sabella/mpc-addin-remote#12**. With an add-in without them the panel
still works (screen, touch, buttons, pads, knobs) but stays unlit; the status bar says so, and the
crossfader and strip report it when touched.

The MPC One keeps its usbmon LED reader, hardware listener and Q-Link bank detection; none of the
above runs for `--model one`.

## Tools

- `tools/render_panel.py <model> <out.png> [skin] [width] [demo]`: the app's panel artwork, offline,
  no Tk needed (`demo` paints made-up lights).
- `tools/preview_layout.py <layout.json> <out.png>`: a labelled wireframe of a layout.
- `tools/press.py <host> <out-dir> NAME...`: press buttons through the app's connection code and save a
  screenshot after each.

## Tested

- Offline: the device tests in `tests/test_devices.py` (layouts, profiles against hand captures, hit
  testing, overlaps, `/leds` and `/input` polling and light mapping, the profile check, the pad image
  cache).
- On an MPC Live III and a Force: screen, touch, buttons, pads, Q-Links; pad, step and button lights;
  the Force's Q-Link displays and crossfader; the Live III touch strip and Q-Link dots. On the Live III
  the app's Q-Link knobs light the same Q-Link on the MPC screen as the hardware ones.

## Open

- Which of a Live III pad's four LED ids is which corner is a best guess (`pad_zone_image`).
- How MPC's button LED values map to dim / bright (`device_led_level`) is read from observation.
- State files (`pad_colors.json` etc.) are shared between models.
