module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Regroup.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Quotient.Thms
public import Silmaril.SSA.Isotope.LetIter.Regroup.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Regroup.Example

/-! # Regression: polling twice per iteration against once

`twoPoll` polls up to twice per iteration and exits immediately after any
`inr` reply. The closed one-poll loop `iter () pollBody0` polls once per
iteration.

- `twoBody_not_oneStep`: one step of `twoPoll`'s body can complete two
  visible exchanges, so it is not a one-request step `oneStep req K` for any
  `req`, `K`. #7831's constructed quotient therefore does not apply to
  `twoPoll`, and no step-aligned functional state map relates it to the
  one-poll loop.
- `two_one_poll_abortEquiv`: the two loops are nevertheless LetIter
  `AbortEquiv`, by the composite of:
  1. `regroup_abortEquiv`: `twoPoll` equals its phase-split loop on
     `unit + unit` (native `Equiv`, no observation);
  2. `iter_abortEquiv_of_obsRuns_oneStep` (#7831): the phase-split loop
     makes one request per step, and its whole-run equality with the parity
     loop is computed in the fully visible model;
  3. `QuotientExample.parity_poll_abortEquiv`: the parity loop equals the
     one-poll loop.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.RegroupExample

open RunExample (PollOp)
open QuotientExample (pollBody0)
open LetCase.Structural.Finite.Stop.PureAtom (CVal CCall CEvent Choice choiceModel mrun)

theorem twoBody_not_oneStep (ch : Choice Unit PollOp) (req : CVal Unit PollOp Ty.unit → CCall Unit PollOp)
    (K : CVal Unit PollOp Ty.unit → CEvent Unit PollOp → CVal Unit PollOp Ty.unit ⊕ CVal Unit PollOp Ty.unit)
    (x : CVal Unit PollOp Ty.unit) :
    mrun (choiceModel false ch) twoD (env₀.snoc ()) ≠ oneStep req K x :=
  twoBody_not_oneStep_proof ch req K x

theorem two_one_poll_abortEquiv :
    LetIter.LocallyNameless.AbortEquiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil twoPoll
      (.iter (Morphism.CaseIter.embed (.unit : LetCase.LocallyNameless.Tm Empty PollOp 0))
        (Morphism.CaseIter.embed pollBody0)) Ty.unit :=
  two_one_poll_abortEquiv_proof

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.RegroupExample
