module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Bound.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Simulate.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Run.Example.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Bound.Example

/-! # Regression: the polling loops are outside finite certification

Their raw observations include, for every `k`, `k` replies `inl ()` followed
by a pending `poll ()` (`SimulateExample.pollLoop_pending`,
`RunExample.poll_pending`). Loop-free terms record at most `opCount` events
(`obs_embed_bounded`), so:

- `pollLoop_not_finite`: the polling loop is not `AbortEquiv` to any typed
  loop-free term;
- `pollG_not_finite`: neither is the compiled original graph `pollG`.

Hence neither has a finite-unfolding certificate (#7731), and the observed
quotient theorems (#7750 and the original-graph transport) cover pairs
outside that fragment.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.BoundExample

open RunExample (PollOp pollG rowU)
open SimulateExample (pollLoop xCtx)

theorem pollLoop_not_finite {u : LetCase.LocallyNameless.Tm Empty PollOp 1}
    (hu : LetCase.LocallyNameless.HasType PollOp (Ctx.nil : Ctx Empty (Ty Unit)) xCtx u Ty.unit) :
    ¬ LetIter.LocallyNameless.AbortEquiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) xCtx pollLoop
      (Morphism.CaseIter.embed u) Ty.unit :=
  pollLoop_not_finite_proof hu

theorem pollG_not_finite {u : LetCase.LocallyNameless.Tm Empty PollOp 1}
    (hu : LetCase.LocallyNameless.HasType PollOp (Ctx.nil : Ctx Empty (Ty Unit)) xCtx u (.coprod .unit .empty)) :
    ¬ LetIter.LocallyNameless.AbortEquiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) xCtx (graphTm pollG rowU)
      (Morphism.CaseIter.embed u) (.coprod .unit .empty) :=
  pollG_not_finite_proof hu

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.BoundExample
