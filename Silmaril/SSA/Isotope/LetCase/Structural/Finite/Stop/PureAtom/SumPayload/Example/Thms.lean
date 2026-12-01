module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumPayload.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumPayload.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumPayload.Example

/-! # A pure lookup with an atom payload

`PayOp` declares `find : atom → atom + unit` pure and `send` effectful.
- `complete` and `complete_let`: for a case on, or a let-binding of,
  `find x`, any continuations that do not call `find` are valid-equal exactly
  when natively equal. The found branch may consume the atom payload.
- `payload_ne_input` and `payload_not_equiv`: sending the found payload is
  separated from sending the input. A choice model answers `find` with a
  payload distinct from the input, without assuming it is fresh or that `find`
  is a request.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumPayload.Example

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

theorem pureSum : PureSum (α := Unit) (Φ := PayOp) false := ExampleProofs.pureSum

theorem complete {C : Ty Unit} {l l' r r' : Tm Empty PayOp 2}
    (dl : Derivation PayOp Γ₀ found l C) (dl' : Derivation PayOp Γ₀ found l' C)
    (dr : Derivation PayOp Γ₀ missing r C) (dr' : Derivation PayOp Γ₀ missing r' C)
    (hl : ProdCalls (α := Unit) false l) (hl' : ProdCalls (α := Unit) false l')
    (hr : ProdCalls (α := Unit) false r) (hr' : ProdCalls (α := Unit) false r') :
    AbortEquiv false Γ₀ oneAtom (.case (.op .find (input.term (Φ := PayOp))) l r)
        (.case (.op .find (input.term (Φ := PayOp))) l' r') C ↔
      ValidAt false (.case (opDerivation find_trg input.derivation) dl dr)
        (.case (opDerivation find_trg input.derivation) dl' dr') :=
  sumCase_iff pureSum ExampleProofs.find_pure find_trg input dl dl' dr dr' hl hl' hr hr'

theorem complete_let {D : Ty Unit} {k k' : Tm Empty PayOp 2}
    (dk : Derivation PayOp Γ₀ (oneAtom.snoc (.coprod (.base ()) .unit)) k D)
    (dk' : Derivation PayOp Γ₀ (oneAtom.snoc (.coprod (.base ()) .unit)) k' D)
    (hk : ProdCalls (α := Unit) false k) (hk' : ProdCalls (α := Unit) false k') :
    AbortEquiv false Γ₀ oneAtom (.let₁ (.op .find (input.term (Φ := PayOp))) k)
        (.let₁ (.op .find (input.term (Φ := PayOp))) k') D ↔
      ValidAt false (.let₁ (opDerivation find_trg input.derivation) dk)
        (.let₁ (opDerivation find_trg input.derivation) dk') :=
  letQuery_iff pureSum ExampleProofs.find_pure find_trg id input dk dk' hk hk'

theorem payload_ne_input :
    ¬ ValidAt false (lookupSendDerivation 0 rfl) (lookupSendDerivation 1 rfl) :=
  ExampleProofs.payload_ne_input

theorem payload_not_equiv : ¬ AbortEquiv false Γ₀ oneAtom sendPayload sendInput .unit :=
  fun h => payload_ne_input (Stop.Pure.validAt_of_abortEquiv _ _ h)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumPayload.Example
