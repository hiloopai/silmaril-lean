module

public import Silmaril.Calculi.SSABridge.Defs
public import Silmaril.SSA.Isotope.LetIter.AbortSequence.Defs

import Silmaril.Proofs.Calculi.SSABridge.Syntax

/-! # Positional changes of context in Neel Krishnaswami's intrinsic syntax. -/

public section

namespace Silmaril.Calculi.SSABridge

open Isotope.LetIter.LocallyNameless

variable {S : SSA.Sig} {Γ Δ : SSA.Ctx S} {A B C : S.Ty} {ε : SSA.Eff}

@[simp] theorem sourceType_typeCode {T : Type} (A : SSA.Ty T) : sourceType (typeCode A) = A := by
  induction A <;> simp [sourceType, typeCode, *]

@[simp] theorem typeCode_sourceType {T : Type} (A : Silmaril.Ty T) : typeCode (sourceType A) = A := by
  induction A <;> simp [sourceType, typeCode, *]

theorem toIter_typed (a : SSA.Tm S ε Γ A) :
    HasType (Op S) .nil (context Γ) (toIter a) (typeCode A) :=
  (derivation a).toHasType

@[simp] theorem slots_index {X : Type} (f : ∀ ⦃A : S.Ty⦄, SSA.Var Γ A → X) (x : SSA.Var Γ A) :
    slots f (index x) = f x :=
  Proofs.slots_index f x

theorem index_surjective (i : Fin Γ.length) : ∃ (A : S.Ty) (x : SSA.Var Γ A), index x = i :=
  Proofs.index_surjective i

@[simp] theorem renMap_index (ρ : SSA.Ren Γ Δ) (x : SSA.Var Γ A) :
    renMap ρ (index x) = index (ρ x) :=
  Proofs.renMap_index ρ x

@[simp] theorem renMap_lift (ρ : SSA.Ren Γ Δ) :
    renMap (ρ.lift (A := A)) = Tm.up (renMap ρ) :=
  Proofs.renMap_lift ρ

@[simp] theorem renMap_wk : renMap (SSA.Ren.wk (Γ := Γ) (A := A)) = Fin.succ :=
  Proofs.renMap_wk

theorem toIter_ren (a : SSA.Tm S ε Γ A) (ρ : SSA.Ren Γ Δ) :
    toIter (a.ren ρ) = (toIter a).rename (renMap ρ) :=
  Proofs.toIter_ren a ρ

theorem toIter_wk (a : SSA.Tm S ε Γ A) : toIter (a.wk (B := B)) = (toIter a).lift :=
  Proofs.toIter_wk a

theorem toIter_up (a : SSA.Tm S .pure Γ A) : toIter (a.up (ε := ε)) = toIter a :=
  Proofs.toIter_up a

@[simp] theorem substitution_index (σ : SSA.Subst Γ Δ) (x : SSA.Var Γ A) :
    substitution σ (index x) = toIter (σ x) :=
  Proofs.substitution_index σ x

@[simp] theorem substitution_lift (σ : SSA.Subst Γ Δ) :
    substitution (σ.lift (A := A)) = Tm.upSub (substitution σ) :=
  Proofs.substitution_lift σ

theorem toIter_subst (a : SSA.Tm S ε Γ A) (σ : SSA.Subst Γ Δ) :
    toIter (a.subst σ) = (toIter a).bsubst (substitution σ) :=
  Proofs.toIter_subst a σ

theorem toIter_subst₁ (b : SSA.Tm S ε (A :: Γ) B) (v : SSA.Tm S .pure Γ A) :
    toIter (b.subst₁ v) = (toIter b).instantiate (toIter v) :=
  Proofs.toIter_subst₁ b v

theorem toIter_substTop (b : SSA.Tm S ε (B :: Γ) C) (v : SSA.Tm S .pure (A :: Γ) B) :
    toIter (b.substTop v) = (toIter b).underBinder.instantiate (toIter v) :=
  Proofs.toIter_substTop b v

theorem toIter_pure (a : SSA.Tm S .pure Γ A) : Pure false (toIter a) :=
  Proofs.toIter_pure a

theorem toIter_wk₁ (a : SSA.Tm S ε (A :: Γ) B) :
    toIter (a.wk₁ (C := C)) = (toIter a).underBinder :=
  Proofs.toIter_wk₁ a

theorem toIter_wk₁₂ {D : S.Ty} (a : SSA.Tm S ε (A :: Γ) B) :
    toIter (a.wk₁₂ (C := C) (D := D)) = (toIter a).underBinder.underBinder :=
  Proofs.toIter_wk₁₂ a

theorem toIter_wk₂ {D : S.Ty} (a : SSA.Tm S ε (B :: A :: Γ) C) :
    toIter (a.ren (SSA.Ren.wk (A := D)).lift.lift) = (toIter a).underTwoBinders :=
  Proofs.toIter_wk₂ a

theorem renMap_typed (ρ : SSA.Ren Γ Δ) : (context Γ).Ren (context Δ) (renMap ρ) :=
  Proofs.renMap_typed ρ

theorem substitution_typed (σ : SSA.Subst Γ Δ) :
    PureTypedSubst false (Γ := .nil) (context Γ) (context Δ) (substitution σ) :=
  Proofs.substitution_typed σ

end Silmaril.Calculi.SSABridge
