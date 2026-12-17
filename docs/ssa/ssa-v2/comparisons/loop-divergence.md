# Divergence under a loop conversion

[**Neel Krishnaswami**][notice] asks in *ssa-v2* whether a program
can change its loop parameter and owned part by a silent computation.
For the standard SC heap, **the two directions of the round comparison
preserve autonomous divergence in any fixed good pool**. From original
to converted, divergence also transfers at the same observer state
after arbitrary finite interaction.

For a [terminating private conversion](loop-silent-transfer.md)
the divergence tests agree after interaction, for arbitrary typed
rounds. Only original-to-converted marks can still separate the
loops. With a single outcome, joining children in each original
round suffices even when feedback erases fresh names.

**With silence alone in case (c),** the converted loop might add
divergence after interaction, or the loops might differ on infinitely
many marked observer moves. A separating observer must pass a
[finite test on the original loop][defs] at **every** depth. If even
one depth fails the test, all three remaining inclusions hold for that
input and observer.

For the [revised standard equation rules](loop-ranks.md), a derived
round equation also transfers infinitely marked runs from original
to converted. With a forward backup this gives the full loop
equation, even for a choice of stores that lose names.

These are independent Silmaril proofs of parts of
`notes/concurrent/ghost.md`, lines 237–283 and 315–331 at
`40205948d21147ae5b2b42aff969102051e0c930`. The comparisons use
Krishnaswami's [five observations][order] and the original
`CValidLab` partial triples. No change to a rule of derivation is needed.

## Directional results

Write `t` and `u` for the original and converted rounds, `e` for
the common exit and `h` for the conversion. Define

- `X = fix e t` and `Y = h ; fix e u`
- `P = t ; edge h` and `Q = h ; u`

Here `;` is stoup substitution. The edge passes exits through
unchanged and applies `h` to feedback. Check [the round order][cuts]
at every admitted original input, for all sufficiently large name sets.

| [Declaration][api] | Round order | Comparison | Extra test |
| --- | --- | --- | --- |
| `forward` | `Q ≤ P` | `Div Y → Div X` | None |
| `backward` | `P ≤ Q` | `Div X → Div Y` | None |
| `backward_divAt` | `P ≤ Q` | `DivAt X s → DivAt Y s` for every observer state `s` | None |
| `forward_divAt` | `Q ≤ P` | `DivAt Y s → DivAt X s` for every `s` | One depth without live feedback |
| `marked` | Either direction | The corresponding inclusion on infinitely many marks | One depth without live feedback |

Supply partial validity of `t`, `u`, `e` and `h`. For the divergence
results give one-way silence at the final result type, `h ; ⊥ ≤ ⊥`.
[Private, totally valid labels][cuts] satisfy it on the standard heap.
These proofs allow threading in either round and the exit. They impose
no multiplicity, purity, confinement or name-retention test on `h`.

The general model hypotheses are equivariance, no invention, W1 and
locality of base actions. For divergence, internal branching of the
receiving side must be finite up to permutations fixing the known
names. The shadow pools return a final result or a loop parameter.
On the converted side the parameter includes a tag for the initial
conversion. [The standard heap][branch] supplies both branching
hypotheses. Observer branching is unrestricted. `marked` needs
neither silence nor a branching hypothesis.

## The finite test and the exact residual

Fix the environment of values, input, admitted part, known names,
initial table, thread, token, observer and initial observer state.
Take `n` original rounds with the common exit included. They return
on the left at an exit and on the right after `n` backedges.
`roundObserver` passes the original observer moves through with
ordinary results tagged on the left. It cannot consume a right result.

`LiveFeedback … n` means that a **finite** run reaches the main
thread poised to return on the right and the observer at a state
with an outgoing move. This last test checks the observer relation.
It does not require the move to fit the pool. At depth zero the
thread is already poised for feedback. A stationary observer fails
the test at every depth.

For the two-way square and silence, `feedback_iff` and `standard`
give the loop equation **if and only if** there is no `Separation`.
A separation consists of one fitting named input and observer with

1. `LiveFeedback … n` for every natural number `n`, and
2. either a state where `Y` can diverge and `X` cannot, or a difference
   in the existence of a run with infinitely many marks.

The finite paths in item 1 may differ with `n`. Item 1 alone does
not establish a counterexample. To exclude item 1, a partial safety
proof for some finite number of original rounds can use
`Pool.leftPost`, which permits only left returns.
`no_feedback_of_leftPost` discharges the observer test and
`feedback_of_leftPost` gives the full equation. The depth may
vary with the input. The rounds can block or diverge.

## Why the infinite witnesses transfer

- [Compactness][compact] turns the prefixed loop into an ordinary
  loop over a sum. Its first round performs the conversion.
  A cutoff after `n + 1` rounds is exactly the conversion followed
  by `n` converted rounds. `prefixed_cuts` uses the
  [stationary limit theorem][limit] in one fixed pool.
- [The proof for a fixed observer][fixed] uses Krishnaswami's
  `LeRet.bot_conv` and `Env.noMv` from `lean/SSA/SC/Thread/EffRConv.lean`
  at `af4f7fae8de3cde1d5b65c66a659fa9fb9e8be50`.
  Silence gives the order of bottom cutoffs both ways. Freeze the
  observer while transporting their divergence. The limit is one
  actual autonomous divergence, even with other threads present.
- To go [from original to converted][walk], follow the original
  finite path. Just before a feedback thread steps, unfold enough
  original rounds to expose the step, with `Y` as fallback. The
  backward square bounds this unfolding by `Y`. After the final
  observer move, use the fixed-pool result at the next feedback
  boundary or replay autonomous steps forever.
- For the other direction and for marks, [retain the path of the
  common tagged rounds][frontier] in Krishnaswami's synchronization
  argument. Compare `n` original rounds with `X` or `Y` as
  fallback. At the first right return, a failed live-feedback test
  means the observer has no move left. Remaining divergence is
  autonomous and infinitely many further marks are impossible.

The last argument does not show how to pass a right return before
another move when feedback is live at every depth. In particular,
the general single-outcome part-changing conjecture and the
many-outcome forward conjecture are unresolved here. For
[stores](loop-flush.md), [pointer overwrites](loop-pointer.md) and
[confined bodies](loop-conversion.md), additional structure gives
stronger results. The [pure-map history example](outer-uniformity.md)
is outside the part-changing standard-heap case.

## Use the standard heap

The conversion below is Krishnaswami's child program. It overwrites
an owned zero cell with one, then passes unit in place of the
address. The comparison accepts arbitrary valid threaded bodies.
In this example [the store projection theorem](loop-projection.md)
proves the equation, so a separating observer cannot exist.

```lean
module

import Silmaril.SSA.LoopConversion.Divergence.Thms
import Silmaril.SSA.LoopConversion.Standard.Thms

namespace SSA.Designated.SC.Std.PrivateStore
open Designated.Ref SSA.Std LoopConversion
open scoped ProdAlg

example {A : Type} [DecidableEq A] [Infinite A]
    {t : Label (A := A) (.prod done loc) loc} {u : Label (A := A) (.prod done done) done}
    (a : CValidLab (.prod output input) t input)
    (b : CValidLab (.prod output output) u output)
    (sq : UniformDer.Square (PoolOrders.SC.Std.poolEq A) output input output t u save) :
    CEqLab (PoolOrders.SC.Std.poolEq A) output (.fix .stoup t) (save.ssubst (.fix .stoup u)) input ↔
      ¬ Divergence.Separation input .stoup t u save :=
  Divergence.standard (SafeRel.ValidLab.stoup (R := scPart (thr A)) scPart_ret output)
    a b typed.forget sq (Labels.silent_of_private equivariantD16 noInventD16 Heap.w1 localActD16
      Store.bridge.i0 priv typed)

end SSA.Designated.SC.Std.PrivateStore
```

The [regression client][client] checks a strict store refinement where
the original can both finish and diverge, a pointer overwrite with a
left-only postcondition, and a tree making `n` backedges before
divergence. The last test distinguishes depths `n` and `n + 1`.

```sh
m=Silmaril.SSA.LoopConversion.Divergence.Thms
lake build --wfail "+$m" +Silmaril.SSA.LoopConversion.Flush.Choice.Thms \
  +Silmaril.SSA.LoopConversion.Reset.Thms +Silmaril.SSA.LoopConversion.Standard.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/loop-conversion/Divergence.lean
lake env leanchecker --fresh "$m"
make check CHECK_TARGETS="+$m"
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[order]: ../krishnaswami-pool-orders.md
[cuts]: loop-cuts.md
[api]: ../../../../Silmaril/SSA/LoopConversion/Divergence/Thms.lean
[defs]: ../../../../Silmaril/SSA/LoopConversion/Divergence/Defs.lean
[branch]: ../../../../Silmaril/SSA/Refinement/UniformSwap/Choices/Thms.lean
[limit]: ../../../../Silmaril/SSA/LocalDivergence/Orbits/Thms.lean
[compact]: ../../../../Silmaril/Proofs/SSA/LoopConversion/Divergence/Compactness.lean
[fixed]: ../../../../Silmaril/Proofs/SSA/LoopConversion/Divergence/Stationary.lean
[walk]: ../../../../Silmaril/Proofs/SSA/LoopConversion/Divergence/Interaction.lean
[frontier]: ../../../../Silmaril/Proofs/SSA/LoopConversion/Divergence/Frontier.lean
[client]: ../../../../tests/ssa/loop-conversion/Divergence.lean
