module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MultiQuery.Example.Defs

/-! # Lookups bound in different orders, repeated, or unused

This reuses the signature of `MultiQuery.Example`: `find : atom → atom + unit`
is pure and `send` is a request, over atoms `x` (slot `1`) and `y` (slot `0`).

- `yxx` binds `find y`, then `find x` twice. After the bindings, slot `0` is
  the second `find x`, slot `1` the first `find x`, slot `2` is `find y`, and
  slots `3` and `4` are `y` and `x`.
- `onlyX` binds `find x` alone.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.QueryReplay.Example

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open MultiQuery.Example

/-- `find y`, then `find x` twice. -/
def yxx : Fin 3 → Query PayOp twoAtoms := Fin.cases findY (fun _ => findX)

/-- `find x` alone. -/
def onlyX : Fin 1 → Query PayOp twoAtoms := fun _ => findX

abbrev yxxAnswers : BoundCtx (Ty Unit) 5 := ((twoAtoms.snoc ansTy).snoc ansTy).snoc ansTy

/-- After `yxx`, send the payload of the second `find x` and then that of
`find y`. -/
def sendAB' : Tm Empty PayOp 5 :=
  .case (.bv 0) (.case (.bv 3) (.let₁ (.op .send (.bv 1)) (.op .send (.bv 1))) .unit) .unit

/-- The same with the sends exchanged. -/
def sendBA' : Tm Empty PayOp 5 :=
  .case (.bv 0) (.case (.bv 3) (.let₁ (.op .send (.bv 0)) (.op .send (.bv 2))) .unit) .unit

def sendAB'Derivation : Derivation PayOp Γ₀ yxxAnswers sendAB' .unit :=
  .case (varDerivation 0 rfl)
    (.case (varDerivation 3 rfl) (.let₁ (sendDerivation 1 rfl) (sendDerivation 1 rfl)) .unit)
    .unit

def sendBA'Derivation : Derivation PayOp Γ₀ yxxAnswers sendBA' .unit :=
  .case (varDerivation 0 rfl)
    (.case (varDerivation 3 rfl) (.let₁ (sendDerivation 0 rfl) (sendDerivation 2 rfl)) .unit)
    .unit

/-- After a single answer, send its payload. -/
def sendNewest : Tm Empty PayOp 3 := .case (.bv 0) (.op .send (.bv 0)) .unit

def sendNewestDerivation : Derivation PayOp Γ₀ (twoAtoms.snoc ansTy) sendNewest .unit :=
  .case (varDerivation 0 rfl) (sendDerivation 0 rfl) .unit

/-- After two answers, send the payload of the newest. -/
def sendNewest₂ : Tm Empty PayOp 4 := .case (.bv 0) (.op .send (.bv 0)) .unit

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.QueryReplay.Example
