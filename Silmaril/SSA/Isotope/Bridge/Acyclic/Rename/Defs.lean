module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Defs
public import Silmaril.SSA.Isotope.LetCase.Categorical.Defs

/-! # Typed renaming of structured acyclic λSSA

`Code.rename ρ` renames the input variables of written single-exit code along
a typed bound renaming `ρ : BoundCtx.Renaming β δ`. Operands are renamed with
their exact derivations (`Derivation.rename`). Every region binder (`let`,
both `let₂` binders, each `case` arm, a `join` block's payload) lifts `ρ`
(`Renaming.up`); a `join` entry keeps `ρ`, since its block parameter is bound
only in the block.
-/

@[expose] public section

universe u v

namespace Silmaril.Isotope.LambdaSSA.Acyclic

open LetCase.LocallyNameless

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]

/-- Rename an operand and its exact derivation along a typed renaming. -/
def Operand.rename {n m : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ m} {A : τ}
    (ρ : BoundCtx.Renaming β δ) (a : Operand Φ β A) : Operand Φ δ A :=
  ⟨a.1.rename ρ.toFun, a.2.rename ρ⟩

/-- Rename written structured code along a typed renaming. -/
def Code.rename : {n m : Nat} → {β : BoundCtx τ n} → {δ : BoundCtx τ m} → {A : τ} →
    BoundCtx.Renaming β δ → Code Φ β A → Code Φ δ A
  | _, _, _, _, _, ρ, .br a => .br (a.rename ρ)
  | _, _, _, _, _, ρ, .let₁ a b => .let₁ (a.rename ρ) (b.rename (ρ.up _))
  | _, _, _, _, _, ρ, .let₂ a b => .let₂ (a.rename ρ) (b.rename ((ρ.up _).up _))
  | _, _, _, _, _, ρ, .case e l r => .case (e.rename ρ) (l.rename (ρ.up _)) (r.rename (ρ.up _))
  | _, _, _, _, _, ρ, .join e b => .join (e.rename ρ) (b.rename (ρ.up _))

/-- The λSSA variable map of a bound renaming (identity out of scope). -/
def natRename {n m : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ m}
    (ρ : BoundCtx.Renaming β δ) (i : Nat) : Nat :=
  if h : i < n then (ρ.toFun ⟨i, h⟩).val else i

end Silmaril.Isotope.LambdaSSA.Acyclic
