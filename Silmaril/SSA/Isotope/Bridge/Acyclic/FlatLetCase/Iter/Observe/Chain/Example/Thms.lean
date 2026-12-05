module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Chain.Example.Defs
public import Silmaril.SSA.Isotope.LetIter.AbortSequence.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Chain.Example

/-! # Regression: three polls per iteration against one

`threePoll` polls up to three times per iteration and exits immediately
after any `inr` reply. `onePoll` polls once per iteration.

`three_one_poll_abortEquiv`: they are LetIter `AbortEquiv`. The proof
applies `PChain.batched_abortEquiv_iff_obsRuns` to chains of length three
and one. Its hypotheses are discharged concretely:
- every phase is `pollBody0`, whose run is one visible poll
  (`QuotientExample.poll_step`);
- the intermediate types are `unit`.

The whole-run equality is computed in three steps:
1. move across phase splitting (soundness of `Chain.regroup_abortEquiv`);
2. compute the split body's run from the per-phase pieces;
3. forget the phase by Elgot uniformity.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.ChainExample

theorem three_one_poll_abortEquiv :
    LetIter.LocallyNameless.AbortEquiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil threePoll onePoll
      Ty.unit :=
  three_one_poll_abortEquiv_proof

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.ChainExample
