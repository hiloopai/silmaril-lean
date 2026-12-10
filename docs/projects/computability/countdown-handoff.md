# A bounded countdown and simulator handoff

One native tape holds two symbol tracks in each physical cell. The counter
uses the little-endian marker-delimited layout from the countdown subroutine.
The simulator track starts with a supplied finite left and right tape segment,
padded with blanks. The simulator head and counter entry align at physical
coordinate one, and the machine table takes the original logical simulator
head and fixed window as parameters. `prepare_views` checks both projections
of this preloaded tape. [`CountdownHandoff.Thms`](../../../Silmaril/Computability/CappedSpace/CountdownHandoff/Thms.lean)

The native countdown runs to its return point and preserves the simulator
symbol at every absolute coordinate. Exhaustion stops there. On a positive
counter and a successful guarded simulator instruction, the return dispatches
one native write and move, guarded by the logical window. This step preserves
the counter symbol at every absolute coordinate. Its simulator projection is
the fixed-window successor, and the new control state records that handoff.
The phase stops after the simulated instruction. The checked examples cover
the cutoff decrement `15 → 14`, simulator moves in both directions, and zero
fuel. [Examples](../../../Silmaril/Computability/CappedSpace/CountdownHandoff/Examples.lean)

For preloaded simulator segments of lengths `L` and `R` and `k` counter bits,
the packed tape and every head position in the round fit in a physical window
of `max(1, L) + max(k + 1, R)` cells. The digits and two markers are included.
If the simulator segments fit in `w` cells and the prepared cutoff is `C - 1`,
the checked upper bound is `w + log₂(C - 1) + 3` physical cells of the paired
alphabet. The bound is on the native tape for this prepared round.

The Lean function `prepare` specifies the initial tape. A native construction
of this layout and cutoff from raw input remains open, as does the driver
that handles all observations and realigns the logical head for the next
round. There is no input-derived work-space bound for the full simulator yet.
