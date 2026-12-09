module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.Defs

/-! # Native LetCase whiskering terms

On `x : Z × X`, left whiskering by `f : X ⟶ Y` destructures `x`, runs `f` on
the right component and re-pairs: `let₂ x (let₁ (f on x₀) (pair x₂ x₀))`.
Right whiskering runs `f` on the left component:
`let₂ x (let₁ (f on x₁) (pair x₀ x₁))`. These follow the thesis term model
(`tensorLeftTm`) on native LetCase syntax.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Syntactic

open Silmaril.Isotope.LetCase.LocallyNameless

variable {τ Φ : Type} [TypeFormers τ] [HasTy Φ τ]

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

/-- Run a one-variable term on the newest variable of an ambient context. -/
abbrev onNewest {n : Nat} (t : Tm Empty Φ 1) : Tm Empty Φ (n + 1) :=
  Tm.rename (fun _ => 0) t

theorem onNewest_hasType {n : Nat} {β : BoundCtx τ n} {A B : τ} {t : Tm Empty Φ 1}
    (h : HasType Φ Γ₀ (.snoc .nil A) t B) : HasType Φ Γ₀ (.snoc β A) (onNewest t) B :=
  HasType.rename ⟨fun _ => 0, fun i => Fin.cases rfl (fun j => j.elim0) i⟩ h

/-- Run a one-variable term on the second-newest variable of an ambient context. -/
abbrev onSecond {n : Nat} (t : Tm Empty Φ 1) : Tm Empty Φ (n + 2) :=
  Tm.rename (fun _ => 1) t

theorem onSecond_hasType {n : Nat} {β : BoundCtx τ n} {A B C : τ} {t : Tm Empty Φ 1}
    (h : HasType Φ Γ₀ (.snoc .nil A) t B) : HasType Φ Γ₀ (.snoc (.snoc β A) C) (onSecond t) B :=
  HasType.rename ⟨fun _ => 1, fun i => Fin.cases rfl (fun j => j.elim0) i⟩ h

/-- The body of left whiskering, in the two unpacked slots. -/
abbrev leftBody {n : Nat} (t : Tm Empty Φ 1) : Tm Empty Φ (n + 2) :=
  .let₁ (onNewest t) (.pair (.bv 2) (.bv 0))

theorem leftBody_hasType {n : Nat} {β : BoundCtx τ n} {Z A B : τ} {t : Tm Empty Φ 1}
    (h : HasType Φ Γ₀ (.snoc .nil A) t B) :
    HasType Φ Γ₀ (.snoc (.snoc β Z) A) (leftBody t) (product Z B) :=
  .let₁ (onNewest_hasType h) (.pair (.bv (ι := 2)) .bv)

/-- Left whiskering `x : Z × X ⊢ let₂ x (let₁ (t x₀) (pair x₂ x₀))`. -/
abbrev leftTm (t : Tm Empty Φ 1) : Tm Empty Φ 1 :=
  .let₂ (.bv 0) (leftBody t)

theorem leftTm_hasType {Z A B : τ} {t : Tm Empty Φ 1} (h : HasType Φ Γ₀ (.snoc .nil A) t B) :
    HasType Φ Γ₀ (.snoc .nil (product Z A)) (leftTm t) (product Z B) :=
  .let₂ (A := Z) (B := A) .bv (leftBody_hasType h)

/-- The body of right whiskering, in the two unpacked slots. -/
abbrev rightBody {n : Nat} (t : Tm Empty Φ 1) : Tm Empty Φ (n + 2) :=
  .let₁ (onSecond t) (.pair (.bv 0) (.bv 1))

theorem rightBody_hasType {n : Nat} {β : BoundCtx τ n} {Z A B : τ} {t : Tm Empty Φ 1}
    (h : HasType Φ Γ₀ (.snoc .nil A) t B) :
    HasType Φ Γ₀ (.snoc (.snoc β A) Z) (rightBody t) (product B Z) :=
  .let₁ (onSecond_hasType h) (.pair .bv (.bv (ι := 1)))

/-- Right whiskering `x : X × Z ⊢ let₂ x (let₁ (t x₁) (pair x₀ x₁))`. -/
abbrev rightTm (t : Tm Empty Φ 1) : Tm Empty Φ 1 :=
  .let₂ (.bv 0) (rightBody t)

theorem rightTm_hasType {Z A B : τ} {t : Tm Empty Φ 1} (h : HasType Φ Γ₀ (.snoc .nil A) t B) :
    HasType Φ Γ₀ (.snoc .nil (product A Z)) (rightTm t) (product B Z) :=
  .let₂ (A := A) (B := Z) .bv (rightBody_hasType h)

end Silmaril.Isotope.LetCase.Syntactic
