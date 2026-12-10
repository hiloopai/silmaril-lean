# Repeated native rounds on the two-cell window

The controller accepts any simulator with two control states and a binary
tape alphabet. The simulated window is `[0, 1]`, and its configuration count
is `2 × 2 × 2² = 16`. The prepared native tape starts the blank simulator and
holds four counter bits encoding the cutoff fuel 15. The counter has markers
at physical positions zero and five and starts at position one. The simulator
cells share positions one and two on the second track.
[`NativeController.Thms`](../../../Silmaril/Computability/CappedSpace/NativeController/Thms.lean)

At a simulator head the table first reads the simulator instruction. An
undefined instruction produces the acceptance predicate's result even if
the counter is empty. An outward move rejects. An inward move saves the
write and target state in finite control and enters the counter at physical
position one. After a successful decrement, a fixed return path reaches the
saved simulator head, performs the write and move, and re-enters the same
ready phase. A zero counter returns rejection without a simulator write.
The 62-state table runs on the same tape across all rounds. The remaining
fuel is stored in the four tape digits.

Lean checks the native round against its expected successor for every counter
word, simulator head position, pair of tape symbols, and pending write and
target state. The proof then composes these rounds and uses the checked tape
adapter to recover the native execution. `decide_native` proves that the
prepared native run halts with the existing fixed-window decider's Boolean
answer and that every head position lies in `[0, 5]`. The proof-only clock
used to check the individual rounds is absent from the native table.

The bound is six physical cells of the paired alphabet for this prepared
layout, including its markers. Native initialization of the prepared tape
from raw input and a uniform controller for wider windows remain open.
The executable examples exercise two successful rounds, an initial halt,
overflow, and a simulator that runs until the counter is exhausted.
[Examples](../../../Silmaril/Computability/CappedSpace/NativeController/Examples.lean)
