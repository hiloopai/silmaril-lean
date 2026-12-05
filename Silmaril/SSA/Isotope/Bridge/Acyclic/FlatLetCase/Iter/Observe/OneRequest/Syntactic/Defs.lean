module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Defs

/-! # Syntactic one-request blocks

- `opFree t`: the LetCase term `t` contains no primitive call.
- `Flat.opFree f`: every operand of the flat code `f` is operation-free,
  including jump arguments and case scrutinees.
- `oneRequestBlock f`: the flat code is `let₁ (op g x) k` with an
  operation-free argument `x` and an operation-free continuation `k`. With
  a fully visible signature, its run is one request then a pure exit or
  jump.

All three are boolean checks on the written syntax.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

universe u

variable {Φ : Type u}

/-- The term contains no primitive call. -/
def opFree {n : Nat} : LetCase.LocallyNameless.Tm Empty Φ n → Bool
  | .fv _ => true
  | .bv _ => true
  | .op _ _ => false
  | .let₁ a b => opFree a && opFree b
  | .unit => true
  | .pair a b => opFree a && opFree b
  | .let₂ a b => opFree a && opFree b
  | .inl a => opFree a
  | .inr a => opFree a
  | .case e l r => opFree e && opFree l && opFree r
  | .abort a => opFree a

/-- Every operand of the flat code is operation-free. -/
def Flat.opFree {labels : Nat} : {n : Nat} → Flat Φ labels n → Bool
  | _, .br _ a => FlatLetCase.opFree a
  | _, .let₁ a b => FlatLetCase.opFree a && Flat.opFree b
  | _, .let₂ a b => FlatLetCase.opFree a && Flat.opFree b
  | _, .case e l r => FlatLetCase.opFree e && Flat.opFree l && Flat.opFree r

/-- **A one-request block**: `let₁ (op g x) k` with operation-free `x` and `k`. -/
def oneRequestBlock {labels : Nat} {n : Nat} : Flat Φ labels n → Bool
  | .let₁ (.op _ x) k => FlatLetCase.opFree x && Flat.opFree k
  | _ => false

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
