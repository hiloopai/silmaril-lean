module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestCommute.Defs

/-! # Two lookups in either order before a request

`find, look : atom → atom + unit` are declared pure and `send : atom → unit`
is a request. Over one input atom `x`:
- `findLook` tests `find(x)` then `look(x)`;
- `lookFind` tests `look(x)` then `find(x)`.

Each leaf is a terminal request spine whose argument is a matched payload.
At the leaf where both lookups find atoms:
- `findLook` has `a = find(x)` at slot `1` and `b = look(x)` at slot `0`;
- `lookFind` has `a` at slot `0` and `b` at slot `1`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestCommute.Example

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

inductive TwoOp where
  | find
  | look
  | send
  deriving DecidableEq

instance : HasTy TwoOp (Ty Unit) where
  src _ := .base ()
  trg
    | .find => .coprod (.base ()) .unit
    | .look => .coprod (.base ()) .unit
    | .send => .unit

instance : HasEff TwoOp Bool where
  eff
    | .find => false
    | .look => false
    | .send => true

abbrev oneAtom : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.base ())
abbrev ansTy : Ty Unit := .coprod (.base ()) .unit

def findKey : Query TwoOp oneAtom := ⟨.find, .var 0 () rfl⟩
def lookKey : Query TwoOp oneAtom := ⟨.look, .var 0 () rfl⟩

theorem find_trg : instrTrg (τ := Ty Unit) findKey.op = ansTy := rfl
theorem look_trg : instrTrg (τ := Ty Unit) lookKey.op = ansTy := rfl

abbrev findLook : ControlTree TwoOp oneAtom := twoTests findKey lookKey find_trg look_trg
abbrev lookFind : ControlTree TwoOp oneAtom := twoTests lookKey findKey look_trg find_trg

/-- `send(j); ()`. -/
def sendLeaf {n : Nat} {Γ : BoundCtx (Ty Unit) n} (j : Fin n) (hj : Γ.get j = .base ()) :
    SpineLeaf TwoOp Γ .unit :=
  ⟨.step .send (.var j () hj) .done, .unit, .unit⟩

/-- `()`. -/
def doneLeaf {n : Nat} {Γ : BoundCtx (Ty Unit) n} : SpineLeaf TwoOp Γ .unit := ⟨.done, .unit, .unit⟩

/-- Send `a` if `find(x)` finds it, otherwise send `b` if `look(x)` does. -/
def findLookA : findLook.SpineFill .unit := ((sendLeaf 1 rfl, sendLeaf 1 rfl), (sendLeaf 0 rfl, doneLeaf))

/-- The same in the opposite order. -/
def lookFindA : lookFind.SpineFill .unit := ((sendLeaf 0 rfl, sendLeaf 1 rfl), (sendLeaf 0 rfl, doneLeaf))

/-- The opposite order, sending `b` when both find atoms. -/
def lookFindB : lookFind.SpineFill .unit := ((sendLeaf 1 rfl, sendLeaf 1 rfl), (sendLeaf 0 rfl, doneLeaf))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestCommute.Example
