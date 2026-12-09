module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Preorder.Defs

/-! # Six primitives with a chain, an incomparable one and a cycle

Every primitive has type `unit → unit + unit`, and the preorder is:
- the chain `a ≤ b ≤ c`, including `a ≤ c`;
- `d`, incomparable to everything else;
- the cycle `e ≤ f ≤ e` with `e ≠ f`, which is not antisymmetric.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PreorderExample

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open Ordered.Preorder (PSig)

/-- Six primitive labels. -/
inductive Lvl where
  | a | b | c | d | e | f
  deriving DecidableEq

/-- The order table: reflexive, the chain `a ≤ b ≤ c`, and the cycle `e ≤ f ≤ e`. -/
def Lvl.leb : Lvl → Lvl → Bool
  | .a, .a | .b, .b | .c, .c | .d, .d | .e, .e | .f, .f => true
  | .a, .b | .b, .c | .a, .c | .e, .f | .f, .e => true
  | _, _ => false

instance : Preorder Lvl where
  le x y := Lvl.leb x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide

local notation "U" => (Silmaril.unit : Ty Empty)
local notation "C2" => Silmaril.coprod (Silmaril.unit : Ty Empty) Silmaril.unit

/-- One fibre of six primitives `unit → unit + unit`. -/
abbrev Sig := PSig Unit (fun _ => Lvl) (fun _ => U) (fun _ => C2)

/-- The primitive with label `l`. -/
abbrev prim (l : Lvl) : Sig := ⟨(), l⟩

/-- `x : unit ⊢ l(x)`. -/
abbrev dOp (l : Lvl) : Derivation Sig Γ₀ (BoundCtx.nil.snoc U) (.op (prim l) (.bv 0)) C2 :=
  .op (f := prim l) (.bv (ι := 0))

/-- `let y = l₁() in l₂()`, in the empty context. -/
abbrev dTwo (l₁ l₂ : Lvl) :
    Derivation Sig Γ₀ .nil
      (.let₁ (.op (prim l₁) (Symbol.unit (Δ := (.nil : BoundCtx (Ty Empty) 0))).term)
        (.op (prim l₂) .unit)) C2 :=
  .let₁ (.op (f := prim l₁) (Symbol.unit (Δ := .nil)).derivation) (.op (f := prim l₂) .unit)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PreorderExample
