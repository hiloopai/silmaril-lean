module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Interleave.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Interleave.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Interleave.Example

/-! # A lookup before a request and a lookup after it

`ask` and `send` are requests, and `find : atom → atom + unit` is declared
pure. Each program runs `find(x)`, then `r ← ask()`, then a late lookup.

- `complete`: for any late `find` lookups over `x` and `r`, and any
  product-calling bodies, the programs are valid-equal exactly when natively
  equal.
- `late_ne_early`: with the late lookup `find(r)`, which depends on the
  reply, sending the late payload is separated from sending the early one.
  - Fix the admissible choice that finds `input 6` on key `input 0` and
    `input 5` on key `input 1`.
  - Validity equates both whole runs in that model at `x = input 0`.
  - Cancelling `ask` at the reply `input 1`, in the same model, leaves
    `send(input 5)` against `send(input 6)`.
- `dup_equiv`: with the late lookup `find(x)`, which repeats the early key
  across the request, sending either payload is natively equal.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Interleave.Example

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)
open ReplyQuery.Example

theorem complete (s s' : Query AskOp afterAsk) (hs : s.op = AskOp.find) (hs' : s'.op = AskOp.find)
    {body body' : Tm Empty AskOp 4} {D : Ty Unit}
    (d : Derivation AskOp Γ₀ (interleaveCtx findX AskOp.ask s) body D)
    (d' : Derivation AskOp Γ₀ (interleaveCtx findX AskOp.ask s') body' D)
    (hb : ProdCalls (α := Unit) false body) (hb' : ProdCalls (α := Unit) false body') :
    AbortEquiv false Γ₀ oneAtom (interleave findX AskOp.ask askArg s body)
        (interleave findX AskOp.ask askArg s' body') D ↔
      ValidAt false (interleaveDerivation findX AskOp.ask askArg s d)
        (interleaveDerivation findX AskOp.ask askArg s' d') :=
  interleave_iff ExampleProofs.pureSum ExampleProofs.ask_effectful askArg findX findX s s'
    ExampleProofs.find_pure ExampleProofs.find_pure (by rw [hs]; exact ExampleProofs.find_pure)
    (by rw [hs']; exact ExampleProofs.find_pure) ExampleProofs.find_not_prod
    ExampleProofs.find_not_prod (by rw [hs]; exact ExampleProofs.find_not_prod)
    (by rw [hs']; exact ExampleProofs.find_not_prod) d d' hb hb'

theorem late_ne_early :
    ¬ ValidAt false (interleaveDerivation findX AskOp.ask askArg findReply sendLateDerivation)
      (interleaveDerivation findX AskOp.ask askArg findReply sendEarlyDerivation) :=
  ExampleProofs.late_ne_early

theorem dup_equiv :
    AbortEquiv false Γ₀ oneAtom (interleave findX AskOp.ask askArg findInput sendEarly)
      (interleave findX AskOp.ask askArg findInput sendLate) .unit :=
  ExampleProofs.dup_equiv

theorem dup_valid :
    ValidAt false (interleaveDerivation findX AskOp.ask askArg findInput sendEarlyDerivation)
      (interleaveDerivation findX AskOp.ask askArg findInput sendLateDerivation) :=
  Stop.Pure.validAt_of_abortEquiv _ _ dup_equiv

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Interleave.Example
