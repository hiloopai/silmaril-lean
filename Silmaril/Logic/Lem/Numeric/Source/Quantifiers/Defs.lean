module

public import Silmaril.Logic.Lem.Numeric.Source.Pattern.Defs
public import Silmaril.Logic.Lem.Indreln.Compile.Quantifier

/-! # Full quantification over a symbolic domain -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Source.Quantifiers
open Core (Fragment Hom TypeModel Model)
open Indreln.Compile (Quantifier quantifierModel)

abbrev FullMap (F : Fragment) := Hom ⟨Quantifier⟩ F

/-- The same universal operator used by the ordinary Lem sugar reader. -/
def Faithful {T : TypeModel} {F} (M : @Model T F) (q : FullMap F) : Prop :=
  @Model.reduct T _ _ q M = @quantifierModel T

def rest (all : Bool) (bs : List (Surface.Binder Surface.Expr)) (body : Surface.Expr) : Surface.Expr :=
  if bs.isEmpty then body else ⟨body.span, .quant all bs body⟩

def fresh (x : String) : Surface.Binder Surface.Expr → Bool
  | .name y => x != y.val
  | _ => false

/-- Full mathematical truth. A function domain ranges over all functions. -/
def holds {α : Type} (all : Bool) (p : α → Bool) : Prop :=
  if all then ∀ x, p x = true else ∃ x, p x = true

open Classical in
noncomputable def truth {α : Type} (all : Bool) (p : α → Bool) : Bool :=
  decide (holds all p)

theorem truth_iff {α : Type} (all : Bool) (p : α → Bool) :
    truth all p = true ↔ holds all p := by simp [truth]

variable {F : Fragment} {k n d : Nat} {cs : List (Constraint k)} {Γ : Context n k d}

def negate (b : Expr F cs Γ .bool) : Expr F cs Γ .bool :=
  .app (.app (.app (.cond .bool) b) (.leaf fun _ _ => .bool false)) (.leaf fun _ _ => .bool true)

/-- Instantiate the operator at exactly the erased binder domain.
The existential is the Boolean dual of the same operator. -/
def bind (q : FullMap F) (all : Bool) (a : Ty n k) (body : Expr F cs (Γ.push a) .bool) : Expr F cs Γ .bool :=
  let op : Expr F cs Γ (.arr (.arr a .bool) .bool) :=
    .primitive fun ν => ⟨⟨_, q _ .all, fun _ => a.erase ν⟩, rfl⟩
  if all then .app op (.lam body) else negate (.app op (.lam (negate body)))

end Silmaril.Logic.Lem.Numeric.Source.Quantifiers
