# Weak Erdős beeping tables

The [Cryptids catalogue](bbchallenge-cryptids.md#next-proof-slices) lists two
Weak Erdős tables. The four-state table marks the attempt in C scanning 0.
The five-state table beeps on an attempt out of D. The Lean theorems
`marked_program` and `companion_program` check that decoding the two
catalogue literals yields the two tables used below, including D's
three undefined cells in the five-state table.

- Four states: `1RB3RA2RA1RB_0LC2RB1RA3RB_0RB1LC2LD3LC_0RB1LD2LD3LD`
- Five states: `1RB3RA2RA1RB_0LC2RB1RA3RB_0LD1LC2LE3LC_0RE---------_0RB1LE2LE3LE`

Both runs start in A at cell zero on the bi-infinite blank tape.
State renaming sends A, B, C, D to A, B, C, E and preserves the whole tape
and absolute head position. Each unmarked attempt takes one companion attempt.
On C/0 the companion takes `0LD`, `0RE`, then `0RB`. The first two moves
restore the head and tape when the cell to the left is blank. The third
move completes the four-state table's `0RB`.

## Reachable tape invariant

The occupied cells in the four-state run form an interval `[0, edge)`.
The head lies between `-1` and `edge`. In A or B the head is nonnegative,
and in C or D it is strictly below `edge`. Only A/0 changes the support.
Its scanned blank is at `edge`, where it writes 1 and extends the interval
by one. The other cells preserve which positions are nonblank.
A left move starts at a nonnegative head and enters C or D below `edge`.
A right move enters A or B and starts below the updated endpoint.
At C/0 the head is therefore at `-1`, and the left neighbor is cell `-2`,
which is blank. This makes D's only defined instruction available in
every detour.

## Timing and observations

Let `s(n) = companionTime n` denote completed companion attempts at
the boundary after `n` four-state attempts. It starts at zero and advances
by three on a marked attempt and by one otherwise. The theorem
`run_at_companionTime` aligns configurations at every boundary.

Attempt times are one-based. A marked attempt at `n + 1` yields an exit
beep at `s(n) + 2`, the middle attempt of the detour. Every positive
companion attempt lies in one of the blocks. The first attempt of every
block and the third attempt of a detour are silent. The theorem `beep_iff`
characterizes all companion beep times, including silence at time zero.
The bounds `n ≤ s(n) ≤ 3n` give both `eventuallySilent_iff` and
`infinitelyOften_iff`.

The theorems concern the two machine traces. The reduction to the
number-theoretic Weak Erdős conjecture is outside this proof.

## Reproduce

```sh
lake build --wfail +Silmaril.Computability.BusyBeaver.Cryptids.WeakErdos.Checks
```

[Public statements](../../../Silmaril/Computability/BusyBeaver/Cryptids/WeakErdos/Thms.lean) ·
[Proofs](../../../Silmaril/Proofs/Computability/BusyBeaver/Cryptids/WeakErdos.lean) ·
[Catalogue PR #6327](https://github.com/hiloopai/silmaril-lean/pull/6327)
