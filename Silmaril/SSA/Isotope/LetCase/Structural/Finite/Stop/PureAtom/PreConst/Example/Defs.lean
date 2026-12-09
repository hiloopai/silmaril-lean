module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreConst.Defs

/-! # Two typed constants feeding a two-level primitive

One atom sort `()`. The signature has:
- two pure constants `zero one : unit → ()`;
- two effectful primitives `lo hi : () → unit`, ordered `lo ≤ hi` but not
  `hi ≤ lo`.

`call l c` applies the primitive `l` to the constant `c`, in the empty context.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreConstExample

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open PreConst (CSig)

/-- Two constant labels. -/
inductive Lit where
  | zero | one
  deriving DecidableEq

/-- Two primitive levels. -/
inductive Lv where
  | lo | hi
  deriving DecidableEq

/-- The order table: everything except `hi ≤ lo`. -/
def Lv.leb : Lv → Lv → Bool
  | .hi, .lo => false
  | _, _ => true

instance : Preorder Lv where
  le x y := Lv.leb x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide

/-- Constants `unit → ()` and primitives `() → unit`. -/
abbrev Sig := CSig Lit (fun _ => ()) Unit (fun _ => Lv) (fun _ => Ty.base ()) (fun _ => Ty.unit)

/-- The constant `c()`. -/
abbrev lit (c : Lit) : Tm Empty Sig 0 := .op (.const c) .unit

/-- The primitive `l` applied to the constant `c`. -/
abbrev call (l : Lv) (c : Lit) : Tm Empty Sig 0 := .op (.prim () l) (lit c)

abbrev dLit (c : Lit) : Derivation Sig Γ₀ (.nil : BoundCtx (Ty Unit) 0) (lit c) (Ty.base ()) :=
  .op (f := (.const c : Sig)) .unit

abbrev dCall (l : Lv) (c : Lit) : Derivation Sig Γ₀ (.nil : BoundCtx (Ty Unit) 0) (call l c) (Ty.unit : Ty Unit) :=
  .op (f := (.prim () l : Sig)) (dLit c)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreConstExample
