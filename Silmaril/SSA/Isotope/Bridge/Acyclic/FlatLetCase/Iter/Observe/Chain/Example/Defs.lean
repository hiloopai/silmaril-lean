module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Chain.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Quotient.Example.Defs

/-! # Polling three times per iteration

Each phase is `pollBody0`: poll `()`; an `inl` reply continues, and `inr y`
exits with `y`. `threeChain` lists the first two phases with their
derivations; `pollBody0` is the third phase.

- `threePoll`: the batched loop. Every iteration polls up to three times
  and exits immediately after any `inr` reply.
- `onePoll`: the one-poll loop, i.e. the batched loop of the one-phase
  chain.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.ChainExample

open RunExample (PollOp)
open QuotientExample (pollBody0 pollD0)

/-- The first two phases, each a `pollBody0` on `unit`. -/
def threeChain : PChain Unit PollOp Ty.unit Ty.unit Ty.unit := .cons pollD0 (.cons pollD0 .nil)

/-- Poll up to three times per iteration. -/
def threePoll : LetIter.LocallyNameless.Tm Empty PollOp 0 :=
  .iter (Morphism.CaseIter.embed (.unit : LetCase.LocallyNameless.Tm Empty PollOp 0))
    ((threeChain.toChain pollBody0).batch (.bv 0))

/-- Poll once per iteration: the batched loop of the one-phase chain. -/
def onePoll : LetIter.LocallyNameless.Tm Empty PollOp 0 :=
  .iter (Morphism.CaseIter.embed (.unit : LetCase.LocallyNameless.Tm Empty PollOp 0))
    (((PChain.nil : PChain Unit PollOp Ty.unit Ty.unit Ty.unit).toChain pollBody0).batch (.bv 0))

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.ChainExample
