# Can one SC round lose ordinal rank?

**A single-round inequality suffices for unrestricted outer uniformity
on runs.** At the two terms of the typed square, take the same named
observer and fitting start. If neither side can produce infinitely many
marks and the target has rank at least ω, require that its rank be at
least that of the source. This check allows names shared with live
children to disappear from the feedback value. It places no bound on
the loop or on the delay until the next mark.

**Neel Krishnaswami**, [*ssa-v2*][credit], `notes/concurrent/equations.md`
§4.6, `refinement.md` §4.14 and `ghost.md` on `fix-unif` and `fix-sim`,
at `4173ea21042244647d00d42c434f76529d35dc65`. These independent
results use his [revised SC order and rules][rules]. The proofs adapt
his finite iteration, loop cutoff and fork–join arguments. The ordinal
inequality is an additional sufficient condition. **It remains open
whether the fixed standard axioms always imply the loop equation.**

## What is compared?

For pure `h`, the source premise term runs `t` and maps its backedge by
`h`. The target premise term maps its input by `h` and runs `t'`.
[The extra test][bound] applies to these exact terms at every admitted
environment, input and part, every sufficiently large known set, every
thread ID, token, table and starting observer state allowed by `Start`
and `Fits`. It does not mention either feedback program.

| Public entry point | Result |
| --- | --- |
| [`SSA.RunOrder.SC.Std.fixUnif_of_noRankDrop`][std] | Four unrestricted partial typings, a pure map, a square derived without unrestricted outer uniformity, and the inequality give `fix s t ≃ h.ssubst (fix s t')` for any common typed exit `s`. |
| [`sound_of_noRankDrop`][std] | For an arbitrary rule set, checking enabled, derivable squares with true premises suffices for all judgments, including nested uses of uniformity. |
| [`unsound_iff_delay_overlap_gap`][std] | Any failure must involve one such square with [unbounded delay][delay], [recurring private overlap][cuts], **and** a [single-round rank drop][gap]. These witnesses can use different starts and observers. |
| [`SSA.Designated.Ref.UniformSwap.noRankDrop_iff`][bridge], [`not_bodyRank_iff_gap`][typed] | Purity identifies the inequality with the absence of a gap. For a valid square, this is equivalent to preserving all well-founded mark tests on the two projected bodies. |
| [`SSA.Pool.UniformSwap.ranked_loop`][pool] | With the nominal and safety hypotheses `UnifHypRev`, transfer of all tests on one round gives transfer of all tests through feedback. Allows invariants indexed by known names. `infs_of_roundRank` gives a single infinitely marked run. |

The [typed proof][typed] takes the identity exit and then composes
with `s`. The [earlier reduction][delay] uses the two directions of
the run square for stuckness. It also supplies termination, coverage,
divergence at each observer endpoint, and reverse marked inclusion.
Only forward autonomous divergence uses finite branching modulo
renaming. The new marked proof needs no branching or name-retention
assumption. It covers `flip` as well as scheduling choices.

## Measuring the remaining marks

Write `Next U y x` if a finite path from `x` can end in a marked move
to `y`. A path may skip other marks. [`acc_iff`][ord] proves that
accessibility of this relation at `x` is exactly absence of a run with
infinitely many marks. Internal divergence is still possible. Mathlib’s
`Acc.rank` at an accessible state is the supremum of successor ranks
plus one, taken separately for each possible next mark.

A [test][tests] is a well-founded tree. A mark requires one reachable
marked move whose successor passes the remaining test. Every member
of a family must pass at the **same starting state**. They may use
different runs. The test “one mark, then all finite counts” has height
ω + 1. Merely passing all finite counts has height ω.

* [`pass_iff_height`, `exists_height` and `below_iff_rank`][ord]
  identify passing with test height at most the accessible state's
  rank. A test attaining the rank exists, including at a limit.
* [`inf_iff`][sys] shows that passing **every** test yields a single
  run. Choose one missed test for each state that misses any. Demand
  that entire family after one mark. Its successor must again pass
  every test. The index family may be as large as the state space.
* [Exact finite word coverage][count] transfers all finite counts.
  Infinite success already transfers for the body square. Thus
  [`gap_iff_rank`][ord] and [`not_roundRank_iff_gap`][separate]
  isolate the only ranks still requiring a comparison.
  Both must be accessible, with **ω ≤ target rank < source rank**.

## Why the induction works

[Composition][pool] splits off the current thread. On changing a
continuation, the [handoff proof][handoff] keeps its unprojected input,
the part and all live descendants in the same context. It compares
continuations at the full known set before shrinking the set again.
An observer never has to guess an inaccessible name.

[At feedback][induction], a gate postpones resumption until a real
mark. Unroll enough source rounds for that prefix, and use the induction
hypothesis on the smaller demand after the mark. This replaces the
continuation with projected feedback. Now change the finite batch of
source rounds by the single-round comparison and bind congruence.
For a family of demands the unrolling length can vary by member.
An infinite sequence of unrelated finite successes is never used
as an infinite run.

[`rank_fork_join` and `rank_join_fork`][laws] discharge both directions
using Krishnaswami’s indexed simulations. Expansion picks a fresh ID
and may rename future allocations. [`no_drop`][example] checks the
changing-ID example directly on the premise terms. No implication
from the complete law table to the inequality is assumed or proved.
A rank drop by itself would refute this sufficient condition. It
would not refute the loop equation. No standard-heap counterexample
is asserted, with or without binary choice.

## Reproduce

Save the Lean block as `Client.lean` in a temporary directory `d`
with an absolute path. Run from the repository root.

```sh
p=Silmaril.SSA.Refinement.UniformSwap
make check CHECK_TARGETS="+$p.RankStandard.Thms +$p.RankLaws.Thms +$p.Example.Thms"
lake env lean -R "$d" -DautoImplicit=false -DwarningAsError=true -o "$d/Client.olean" "$d/Client.lean"
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" leanchecker --fresh Client' sh "$d"
```

```lean
module
import Silmaril.SSA.Refinement.UniformSwap.RankStandard.Thms
import Silmaril.SSA.Refinement.UniformSwap.RankLaws.Thms
import Silmaril.SSA.Refinement.UniformSwap.Example.Thms

namespace SSA.Sys.MarkRank

example : height (.more (.all ℕ count)) = Order.succ Ordinal.omega0 := by
  rw [height, height]
  simp only [height_count, Ordinal.iSup_natCast]

example {Z : Type} (U : Sys Z) {s t : Z}
    (a : Acc (Next U) s) (b : Acc (Next U) t) (le : a.rank ≤ Ordinal.omega0) :
    ¬ Gap U s U t := by
  rintro gap
  obtain ⟨_, _, big, gt⟩ := gap_iff_rank.mp gap
  exact (not_lt_of_ge (show a.rank ≤ b.rank from le.trans big)) gt

end SSA.Sys.MarkRank

namespace SSA.Designated.SC.Std.UniformSwap
open UniformReserve.Fresh

example : Ref.UniformSwap.NoRankDrop M left right := no_drop

example : ¬ Ref.UniformSwap.BodyGap M source target erase :=
  (Ref.UniformSwap.noRankDrop_iff (t := source) (t' := target)
    (h := erase) (.lam (.app .unit .stoup))).mp no_drop

end SSA.Designated.SC.Std.UniformSwap

namespace SSA.RunOrder.SC.Std
open Designated.Ref Designated.Ref.UniformSwap
open scoped ProdAlg

example {R : Bool → SSA.Ref.CRuleD16 → Prop} (bad : ¬ Sound ℕ R) :
    ∃ x : OuterSquare ℕ R, UniformDer.Square (poolEq ℕ) x.K x.M x.M' x.t x.t' x.h ∧
      ¬ NoRankDrop x.M (x.t.ssubst (.pair (.fst .stoup) (x.h.ssubst (.snd .stoup)))) (x.h.ssubst x.t') := by
  obtain ⟨x, sq, _, _, gap⟩ := unsound_iff_delay_overlap_gap.mp bad
  exact ⟨x, sq, fun ok => (noRankDrop_iff x.pure).mp ok gap⟩

end SSA.RunOrder.SC.Std
```

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[rules]: ../krishnaswami-run-order.md
[delay]: run-uniformity.md
[cuts]: mark-uniformity.md
[std]: ../../../../Silmaril/SSA/Refinement/UniformSwap/RankStandard/Thms.lean
[bound]: ../../../../Silmaril/SSA/Refinement/UniformSwap/RankBound/Defs.lean
[gap]: ../../../../Silmaril/SSA/Refinement/UniformSwap/RankSeparation/Defs.lean
[bridge]: ../../../../Silmaril/SSA/Refinement/UniformSwap/RankBound/Thms.lean
[typed]: ../../../../Silmaril/SSA/Refinement/UniformSwap/RankTyped/Thms.lean
[pool]: ../../../../Silmaril/SSA/Refinement/UniformSwap/RankSquare/Thms.lean
[ord]: ../../../../Silmaril/SSA/Refinement/UniformSwap/RankOrdinal/Thms.lean
[tests]: ../../../../Silmaril/SSA/Refinement/UniformSwap/Rank/Defs.lean
[sys]: ../../../../Silmaril/SSA/Refinement/UniformSwap/Rank/Thms.lean
[count]: ../../../../Silmaril/SSA/Refinement/RunUniformity/Stall/Thms.lean
[separate]: ../../../../Silmaril/SSA/Refinement/UniformSwap/RankSeparation/Thms.lean
[handoff]: ../../../../Silmaril/Proofs/SSA/Refinement/UniformSwap/RankCompose.lean
[induction]: ../../../../Silmaril/Proofs/SSA/Refinement/UniformSwap/RankFeedback.lean
[laws]: ../../../../Silmaril/SSA/Refinement/UniformSwap/RankLaws/Thms.lean
[example]: ../../../../Silmaril/SSA/Refinement/UniformSwap/Example/Thms.lean
