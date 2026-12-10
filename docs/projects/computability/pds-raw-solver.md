# The raw PDS solver: packer, handoff, prepared query machine

[The packer](pds-pack.md) ends at its handoff `hand` with `Store.queryFrame` on one stack.
[The prepared query machine](pds-store.md) `Store.wProgram` starts from `queryFrame` on its
`cand` stack. [The preflight](pds-preflight.md) runs the semantic validator in front of the
packer. This topic joins the three into **one** `Turing.TM2` program that starts on raw bits.

## The join ([`PackSolver`](../../../Silmaril/Computability/Pds/PackSolver/Defs.lean))

`solveProgram F hand` is generic in the front `F`. `F` can be any machine over the packer's
stacks `Pack.PStk` and state `Grammar.St` with a handoff label.

| component | joined form |
| --- | --- |
| stacks | `PStk ⊕ WStk`. The packer's `frame` **is** `wProgram`'s `cand`: every front statement on `frame` acts on `.inr .cand` (`frontStmt`), and the left `frame` slot stays empty. Nothing is copied at the handoff. |
| state | `St × WSt`. The front uses the first component and `wProgram` the second. |
| labels | `Λf ⊕ Option WLbl`: the front's, `wProgram`'s (`some`), and the answer read (`none`). |
| front | `frontStmt (F l)`, except at `hand`, which **only** is retargeted to `wProgram`'s entry `.fg0`. |
| back | `backStmt (wProgram l)`. A halt becomes a jump to the answer read. |
| answer read | pops `wProgram`'s answer token off its key stack into the first state component (`accept` for `bitSym true`), then halts. |

The overhead is exactly two transitions: the handoff and the read. The theorems:

- `stepAux_front` and `stepAux_back`: transition preservation for one statement.
- `front_running`, `front_halted` and `back_run`: exact runs.
- `hand_stacks`: the packer's handoff stacks are `wProgram`'s entry stacks.

`packSolve_run` uses the packer itself as the front. From the packer's raw start, on bits that
`rawQuery` decodes to a `Checker.valid` query, the joined machine halts with the exact
reachability answer. It takes at most `assembleBound q + 2 + 2 ^ (129 · (|frame| + 1))`
transitions: the packer's charge including its normalization, the overhead, and
`Normalize.normalized_reaches`.

## The whole raw solver ([`RawSolver`](../../../Silmaril/Computability/Pds/RawSolver/Defs.lean))

`rawProgram` is `solveProgram (Preflight.preProgram packDown) (.inr .hand)`: the validator, then
the packer, then the prepared query machine. `rawSolver` packages it as a
`UniformHaltingClock.Program` with input alphabet `Bool`. `rawClock` is `2 ^ (1024 · (|bs| + 1))`.

| theorem | statement |
| --- | --- |
| `rawSolver_reject` | every raw list the validator rejects (odd, truncated, malformed, trailing, or decoding to an invalid query) returns `false` within `Clause.clBound |bs|` |
| `rawSolver_valid` | on a valid decoded query, it returns the exact reachability answer within `rawClock` |
| `total_le` | the clock covers the validator's polynomial (`clBound L ≤ 2 ^ (6L + 32)`), the packer's `50 · (|bs| + 1)^3`, and `2 ^ (129 · (|frame| + 1))` with `2 · |frame| ≤ |bs| + 12` |

Kernel regressions on actual raw bits:

| input | result |
| --- | --- |
| a valid query that reaches the target set | `true` at 3085 transitions |
| the same query about the empty stack | `false` at 2546, decided by `wProgram` |
| an invalid query (queried state not a control root) | `false` at 1483, before the packer runs |
| truncated / trailing odd bit / trailing token | `false` at 26 / 50 / 50 |
| a valid query declaring `inl 0` twice | `true` at 3366, after the on-machine normalization; covered by `rawSolver_decides` |

## Repeated declarations: closed by on-machine normalization

`Checker.valid` allows repeated declarations, and #7944's discharge of the prepared query's
charges needs a duplicate-free declaration list (`Store.PreparedValid.nodup`). The packer now
closes this gap **on the machine**, without changing the raw language. Between syntax success
and the assembly, `Pack.norm_run` does two things:

- it deduplicates the declaration records, keeping first occurrences;
- it deduplicates each edge's obligation records the same way, and rewrites the edge's count.

The machine's result is `Pack.normStream q`. On a valid query that equals #8940's
`Normalize.normQuery q` (`Pack.normStream_eq_normQuery`), and
`Normalize.normalized_reaches` decides the original question on it. The normalization costs at
most cubic time in `|bs|` (`Pack.pack_assemble_le`). The prepared query's charge is still measured
in the **original** frame's length.

## The final theorems

| theorem | statement |
| --- | --- |
| `RawSolver.rawSolver_valid` | on **every** valid decoded query, repeated declarations included: the exact reachability answer within `rawClock` |
| `RawSolver.rawSolver_decides` | on **every** raw list: halts within `2 ^ (1024 · (|bs| + 1))` transitions with exactly `rawReach bs` |
| `RawSolver.task_rawSolver` | `RawClass.Task.rawSolver` |
| `RawSolver.exptime_rawReach` | `Complexity.EXPTIME .binary (natLanguage rawReach)`, unconditionally |

The kernel regression runs a valid query that declares `inl 0` twice through the whole solver.
It answers `true` at 3366 transitions, and the decision theorem covers it. No hardness is claimed.
