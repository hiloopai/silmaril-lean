# Bounded counter seeks and round scheduling

The counter entry stays at physical coordinate one as the simulator head
moves. The native seek holds its current index and target index in finite
control for the fixed physical window. Each instruction rewrites the scanned
symbol unchanged and moves one cell toward the target. The proof counts the
exact number of native moves, keeps every head position within the prepared
union of the two tracks, and preserves both symbols at every absolute cell.
[`CountdownDriver.Thms`](../../../Silmaril/Computability/CappedSpace/CountdownDriver/Thms.lean)

From the moved head produced by a guarded simulator handoff, the outward leg
reaches the original counter entry. The return leg uses the saved simulator
index as its control target and restores the exact relative tape and head.
The same seek theorem applies if the caller supplies a changed tape at the
counter entry. The example executes a native simulator step followed by both
seek legs and checks the counter digit and simulator mark at their shared
physical cell. [Examples](../../../Silmaril/Computability/CappedSpace/CountdownDriver/Examples.lean)

The binary-word reference loop checks the cap and observes a halt before
requiring a decrement. A live transition with zero remaining fuel rejects,
and a window-overflow successor rejects. Lean proves equality with the
fixed-window decider, and the positive live iteration theorem relates the
logical recursive call to one prepared native decrement and simulator step.

The cell bound is for the native seek legs on the already prepared physical
window. The reference loop uses Lean functions for the binary word and the
simulator state. The remaining native controller must perform the preflight
observations and connect the counter, seek, and update phases on the existing
tape, without repacking or changing the counter entry between rounds. The
input-derived tape and cutoff initializer and a native end-to-end decision
theorem remain open.
