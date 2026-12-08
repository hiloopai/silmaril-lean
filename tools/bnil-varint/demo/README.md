# The memory trace

**Download [index.html](index.html) and double-click it.** That one file contains
the lesson, drawings, recorded observations and source excerpts. A modern
browser can open it directly from disk with the network off. No server,
installation or neighboring files are needed.

Press **Play** for the 2 minute 46 second guided animation. Follow the carry
from 127 to 128, predict the first write and see what a return value misses.
The lesson advances on its own. To inspect an idea, pause and drag the
timeline, use the step buttons, or jump to a chapter.

- **Space** plays or pauses from the page. **← / →** step through the
  explanation. **Home / End** seek to the start or finish. Focused controls
  retain their native keyboard actions. **Escape** closes a dialog.
- In **Order**, predict which byte arrives first. In **Test**, erase and
  restore the last scratch read in a *copy* of the trace. This reproduces
  [the replay’s dropped-event test](../replay.py#L149-L170) on its first
  eight-byte case, 2⁴⁹. The display counts from 1, so event **#25** is
  index 24 in the log. The next event, index 25, writes the same byte to
  a different address. The recording stays intact.
- **Explore traces** includes all 34 public inputs and three direct helper
  calls. Select a case to see its returns, encoded bytes and ordered events.
  Expand **Inside the emitted programs** for the two real store excerpts.
- **Read along** gives a text version, also shown when JavaScript is off.
  The player respects reduced motion by showing each scene’s settled state.

## Evidence and proof

The page displays one agreed recording per case. It runs no backends.
[Evidence and reproduction](EVIDENCE.md) explains the three lift levels,
the comparison of Lean BNIL, compiled Sail and VeIR, and the limits of the
111 trials. The comparison includes explicit memory accesses in order. A
different observation contract could permit different optimizations.

The [Lean companion](LEAN.md) proves a separate one-byte example for every
byte and runs it at `0x81`. Neither this theorem nor the finite replay proves
general projection soundness or validates Binary Ninja’s original lift.

## Rebuild and test

From the repository root, Python 3.10+ assembles the checked-in HTML
deterministically. Edit [src/](src/), then commit the rebuilt page.
[score.js](src/score.js) sets the narration and timing. Each drawing is a
function of the playhead so it can be scrubbed in either direction.

```sh
python3 tools/bnil-varint/demo/build.py
python3 tools/bnil-varint/demo/build.py --check
```

For the browser regression test, use Node.js 22+ with Playwright and
Chromium installed. Set `CHROME` to use another Chromium executable.
For a global Playwright install, run

```sh
NODE_PATH=$(npm root -g) node tools/bnil-varint/demo/test.cjs
```

The test copies only the HTML to a temporary directory and exercises it
offline on desktop and touch viewports. To independently regenerate and
compare [evidence.json](evidence.json), follow the
[backend instructions](EVIDENCE.md#reproduce-or-check).
