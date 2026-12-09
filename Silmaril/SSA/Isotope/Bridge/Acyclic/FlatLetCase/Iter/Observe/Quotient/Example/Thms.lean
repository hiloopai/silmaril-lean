module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Quotient.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Quotient.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Quotient.Example

/-! # Regression: a constructed quotient equates two closed polling loops

- `poll_step`, `parity_step`: each body makes one visible request per step
  (computed choice-model runs).
- `parity_poll_obsRuns`: the loops have equal raw observations. This is
  established semantically, in the fully visible model, by Elgot uniformity
  of `CObs` along the map forgetting the parity. It is not an equation
  between programs.
- `parity_poll_abortEquiv`: hence they are LetIter `AbortEquiv`, by
  `iter_abortEquiv_of_obsRuns_oneStep`. No state map or dispatcher is
  supplied. The construction merges the two parity states and the polling
  state into one observation class.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.QuotientExample

open RunExample (PollOp)

theorem parity_poll_obsRuns :
    ObsRuns (false : Bool) (BoundCtx.nil : BoundCtx (Ty Unit) 0)
      (.iter (Morphism.CaseIter.embed (.unit : LetCase.LocallyNameless.Tm Empty PollOp 0))
        (Morphism.CaseIter.embed pollBody0))
      (.iter (Morphism.CaseIter.embed (.inl .unit : LetCase.LocallyNameless.Tm Empty PollOp 0))
        (Morphism.CaseIter.embed parityBody0)) Ty.unit :=
  QuotientExample.parity_poll_obsRuns_proof

theorem parity_poll_abortEquiv :
    LetIter.LocallyNameless.AbortEquiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil
      (.iter (Morphism.CaseIter.embed (.unit : LetCase.LocallyNameless.Tm Empty PollOp 0))
        (Morphism.CaseIter.embed pollBody0))
      (.iter (Morphism.CaseIter.embed (.inl .unit : LetCase.LocallyNameless.Tm Empty PollOp 0))
        (Morphism.CaseIter.embed parityBody0)) Ty.unit :=
  parity_poll_abortEquiv_proof

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.QuotientExample
