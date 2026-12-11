# Binary countdown on a marked work tape

The counter subroutine uses the native `BusyBeaver.Machine.step` relation. The
caller supplies a tape with a lower marker at coordinate zero, `k` little-endian
binary digits, and an upper marker at coordinate `k + 1`. The tape is blank
outside the markers. The entry head is at coordinate one, on the upper marker
when `k = 0`. [`BinaryCountdown.Thms`](../../../Silmaril/Computability/CappedSpace/BinaryCountdown/Thms.lean)

The five-state machine scans right to discharge the borrow and returns to
coordinate one via the lower marker. A positive input returns its predecessor
and reports success in the finite control. A zero input returns the zero word and
reports exhaustion. The native trace proof keeps every head position in
`[0, k + 1]`, so the entire decrement uses at most `k + 2` tape cells including
both markers. The result tape has the same width and markers as the input.

For a configuration cutoff `count`, the CappedSpace transition fuel is
`count - 1`. The checked encoding has value `count - 1` and uses exactly
`log₂(count - 1) + 1` digits with Lean's convention `log₂(0) = 0`. Its counter
window thus has `log₂(count - 1) + 3` cells. The executable tape example uses
the width-two fixed-window configuration count for two states and two symbols,
and checks that the native subroutine takes the encoded fuel from 15 to 14.
[Examples](../../../Silmaril/Computability/CappedSpace/BinaryCountdown/Examples.lean)

The work-cell result covers this subroutine on a preloaded tape. Integrating
it requires a machine that lays out the cutoff, stores the simulated tape and
control state alongside it, invokes the decrement between simulated steps, and
checks overflow and acceptance. A resource bound for that integrated machine
remains open.
