# Collatz iteration and cycle search

`Silmaril.Computability.Collatz` defines the ordinary per-input loop and
searches for nontrivial positive cycles. A cycle witness consists of a
positive start and a positive return time. The orbit must return to its start
and avoid 1 at every position
before that return. The return time need not be minimal. The proof repeats the
witnessed lap to show that the positive start never reaches 1. An unbounded
orbit can also be a Collatz counterexample, and this search covers only
periodic counterexamples.
[Timothy Chow’s cycle-search construction](https://scottaaronson.blog/?p=2725#comment-1085233)

## Per-input halting and sequential beeps

The per-input loop tests its current value for 1, stops on success, and
otherwise performs one ordinary Collatz update. `haltsWithin fuel n` executes
this loop with a budget of `fuel` updates. It reports success exactly when some
iterate at index at most `fuel` equals 1. In particular, input 1 succeeds
with zero updates. `orbitHalts_iff` gives the unbounded per-input equivalence,
and `conjecture_iff_all_inputs_halt` states that the Collatz conjecture is
halting on every positive input.

A sequential program starts at 1 and runs this loop on each successive
integer. On success it emits one beep and advances to the next input.
`EmitsAtLeast k` records the first `k` completions in order as a finite trace
of successful per-input runs. `emitsInfinitely_iff` states that all such
prefixes exist exactly when the conjecture holds. `eventuallyQuiet_iff`
states that a finite prefix with no next beep exists exactly when there is
a positive counterexample. After `k` beeps, a missing next beep identifies
input `k + 1` as a counterexample. The checked positive example traces the
first three beeps using 0, 1 and 7 ordinary updates on inputs 1, 2 and 3.

## Counts and search order

- An ordinary update sends even `n` to `n / 2` and odd `n` to `3*n + 1`.
  `iterate 0 n` is `n`. A period counts ordinary updates.
- The accelerated map combines an odd update with the ensuing division by 2.
  `acceleratedStep_eq_iterate` gives one ordinary update on even inputs and two
  on odd inputs. For example, the accelerated step from 3 goes directly to 5
  through the ordinary intermediate value 10. The checker uses the ordinary
  map throughout. [Michel, §1](https://arxiv.org/html/1409.7322v1#S1)
- Diagonal `d` checks the pairs with `start + period = d + 2`, in ascending
  start order. It halts the search on the first accepted pair. A bound of
  `stages` includes exactly the first `stages` diagonals. Thus a cycle with
  start `n` and period `k` guarantees a hit within `n + k - 1` stages,
  possibly at an earlier witness. `searchWithin_eq_none_iff` gives the
  exact meaning of a miss. `searchWithin_persistent` guarantees that
  successful prefixes agree as the bound grows.

`Returns w` is the finite-prefix observation of the unbounded search. Its
definition is existential over natural numbers and `searchWithin` computes
each finite prefix. `searchWithin_succ` specifies how to extend a prefix by one
stage. `exists_returns_iff` proves completeness for nontrivial positive cycles,
and `returns_counterexample` proves soundness for positive counterexamples.

`Examples.lean` checks the first diagonals, the empty search, a small bounded
miss, the distinction between zero and positive periods, and rejection of
the familiar `2 → 1 → 4 → 2` loop even though it returns to 2. Build the
definitions, theorems and examples with the pinned toolchain.

```sh
lake build --wfail +Silmaril.Computability.Collatz.Thms +Silmaril.Computability.Collatz.Examples
```

## Future binary machines

For a concrete per-input TM, generate a binary transition table with a
checkpoint for a represented natural and routines for testing 1, inspecting
parity, dividing by 2, and computing `3*n + 1` with a carry. Use the pair
encoding `10` for bit 0 and `11` for bit 1, least significant bit first on
an otherwise zero tape, as in Michel's input convention. Prove that each
checkpoint other than 1 reaches the next checkpoint in finitely many tape
steps, with the natural updated exactly by `step` and no intervening halt.
At 1 the machine takes the terminal action. This proves halting iff
`OrbitHalts n` on each positive `n` encoded on an otherwise blank tape.
[Michel, §5.4](https://arxiv.org/html/1409.7322v1#S5.SS4)

The blank-tape beeping variant can use the same arithmetic routines with
two unbounded counters for the current input and current orbit value. Its
initializer sets both to 1. On reaching 1, use one entry into a designated
control state as the beep, then increment the input and copy it into the
orbit counter. The compiled trace should preserve and reflect the ordered
beeps with finite progress between source checkpoints and no beep during
an ordinary arithmetic update. The observable is
state entry, so time spent in other control states contributes only tape
steps. Verify that the target produces a prefix of `k` beeps exactly when
`EmitsAtLeast k` holds.

### Cycle search contract

A future construction can simulate the stage loop given by
`searchWithin_succ` on a single bi-infinite binary tape with all-zero blank,
head at the origin and a designated start state. A finite table and a decoder
for its terminal configuration should satisfy the following obligations.

1. The blank start reaches the representation of diagonal zero in finitely
   many transitions, with stage and candidate counters represented without
   a fixed word-size bound.
2. From each represented stage, the machine processes its finite candidate
   list in the source order. Each candidate check terminates, implements
   `checkCycle`, and preserves the counters for the next candidate. A
   rejected stage reaches the next stage in finitely many transitions.
3. Acceptance takes the terminal action with the encoded witness. Every
   terminal run decodes a witness returned by the source. Conversely, for
   each `w` with `Returns w`, the blank run reaches a terminal configuration
   decoding `w`. Together these give a halting equivalence with existence of
   a nontrivial positive cycle.
4. The terminal action counts once under the BB Challenge convention. Tape
   transitions, source stages and ordinary Collatz updates have separate
   counts. Any exact first-halt count needs a proof about that concrete table.
   [BB Challenge, machine and step conventions](https://arxiv.org/html/2509.12337v1#S2)

The code here supplies the source search and its finite-prefix semantics.
The machine obligations apply when there is a concrete target table.

## Related machines

Antihydra is a six-state blank-tape machine for a different arithmetic
recurrence. Michel’s binary M8 simulates the accelerated Collatz map on an
encoded input and halts when that orbit reaches 1. Both are useful reference
machines for their respective semantics.
[Antihydra analysis](https://www.sligocki.com/2024/07/06/bb-6-2-is-hard.html) ·
[Michel, §5.4 and Theorem 5.4](https://arxiv.org/html/1409.7322v1#S5.SS4)

James Chang’s **ZF192** has an upstream Lean verification for first-order ZF.
Its nonhalting and unprovability of nonhalting results assume consistency of
that ZF presentation. Unprovability of halting additionally uses arithmetic
Σ₁-soundness. The conclusion is about the literal ZF192 table and the given ZF
formalization.
[ZF192 statement](https://github.com/jamesyc/BusyBeaver/blob/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/ZF192/ProofSources/ZF192/Statement.lean) ·
[ZF192 solution](https://github.com/jamesyc/BusyBeaver/blob/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/ZF192/ProofSources/ZF192/Solution.lean)

**K230** and **Wade’s 549-state construction** are ZFC inconsistency searches
through calculi equiconsistent with ZFC. K230’s upstream Rocq theorem gives the
external equivalence between blank-tape halting and a finite refutation in a
specified first-order ZFC presentation. Wade’s pinned NQL source generates the
549-state machine and gives a written argument for its ZFC connection. An
external halting-to-refutation equivalence supplies a correspondence with
object-theory proofs. An internal consistency or independence result needs
its own argument.
[K230 theorem](https://github.com/elliotglazer/k230-rocq/blob/3142e4dd980f0be12f4abb636c4ae2528afc17eb/coq/tm/Correct230.v) ·
[Wade’s pinned 549-state source](https://github.com/andrew-j-wade/metamath-turing-machines/blob/5d676aec074a94f598959cb3b7733a8f7781762f/zf2.nql)
