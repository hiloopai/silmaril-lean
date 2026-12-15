module

public import Silmaril.Calculi.SSABridge.Defs
public import Silmaril.SSA.Isotope.LetIter.AbortSequence.Defs

/-! Positional changes of context in Neel Krishnaswami's intrinsic syntax. -/

public section

namespace Silmaril.Calculi.SSABridge.Proofs

open Isotope.LetIter.LocallyNameless

variable {S : SSA.Sig} {Γ Δ : SSA.Ctx S} {A B C : S.Ty} {ε : SSA.Eff}

@[simp] theorem slots_index {X : Type} (f : ∀ ⦃A : S.Ty⦄, SSA.Var Γ A → X) (x : SSA.Var Γ A) :
    slots f (index x) = f x := by
  induction x with
  | z => rfl
  | s x ih => exact ih (fun _ y => f (.s y))

theorem index_surjective (i : Fin Γ.length) : ∃ (A : S.Ty) (x : SSA.Var Γ A), index x = i := by
  induction Γ with
  | nil => exact i.elim0
  | cons A Γ ih =>
    refine Fin.cases ⟨A, .z, rfl⟩ (fun j => ?_) i
    obtain ⟨B, x, rfl⟩ := ih j
    exact ⟨B, .s x, rfl⟩

@[simp] theorem renMap_index (ρ : SSA.Ren Γ Δ) (x : SSA.Var Γ A) :
    renMap ρ (index x) = index (ρ x) :=
  slots_index _ x

@[simp] theorem renMap_lift (ρ : SSA.Ren Γ Δ) :
    renMap (ρ.lift (A := A)) = Tm.up (renMap ρ) := by
  funext i
  obtain ⟨_, x, rfl⟩ := index_surjective i
  rw [renMap_index]
  cases x with
  | z => rfl
  | s x => exact congrArg Fin.succ (renMap_index ρ x).symm

@[simp] theorem renMap_wk : renMap (SSA.Ren.wk (Γ := Γ) (A := A)) = Fin.succ := by
  funext i
  obtain ⟨_, x, rfl⟩ := index_surjective i
  exact renMap_index _ x

theorem toIter_ren (a : SSA.Tm S ε Γ A) (ρ : SSA.Ren Γ Δ) :
    toIter (a.ren ρ) = (toIter a).rename (renMap ρ) := by
  induction a generalizing Δ <;>
    simp only [SSA.Tm.ren, toIter, Tm.rename, renMap_index, renMap_lift, *]

theorem toIter_wk (a : SSA.Tm S ε Γ A) : toIter (a.wk (B := B)) = (toIter a).lift := by
  simp only [SSA.Tm.wk, toIter_ren, renMap_wk, Tm.lift]

theorem toIter_up (a : SSA.Tm S .pure Γ A) : toIter (a.up (ε := ε)) = toIter a := by
  induction Γ, A, a using SSA.Tm.up.induct <;> simp only [SSA.Tm.up, toIter, *]

@[simp] theorem substitution_index (σ : SSA.Subst Γ Δ) (x : SSA.Var Γ A) :
    substitution σ (index x) = toIter (σ x) :=
  slots_index _ x

@[simp] theorem substitution_lift (σ : SSA.Subst Γ Δ) :
    substitution (σ.lift (A := A)) = Tm.upSub (substitution σ) := by
  funext i
  obtain ⟨_, x, rfl⟩ := index_surjective i
  rw [substitution_index]
  cases x with
  | z => rfl
  | s x =>
    change toIter (σ x).wk = (substitution σ (index x)).lift
    rw [substitution_index, toIter_wk]

theorem toIter_subst (a : SSA.Tm S ε Γ A) (σ : SSA.Subst Γ Δ) :
    toIter (a.subst σ) = (toIter a).bsubst (substitution σ) := by
  induction a generalizing Δ <;>
    simp only [SSA.Tm.subst, toIter, Tm.bsubst, substitution_index, substitution_lift, toIter_up,
      *]

theorem toIter_subst₁ (b : SSA.Tm S ε (A :: Γ) B) (v : SSA.Tm S .pure Γ A) :
    toIter (b.subst₁ v) = (toIter b).instantiate (toIter v) := by
  rw [SSA.Tm.subst₁, toIter_subst, Tm.instantiate]
  apply Tm.bsubst_congr
  intro i
  obtain ⟨_, x, rfl⟩ := index_surjective (Γ := A :: Γ) i
  rw [substitution_index]
  cases x <;> rfl

theorem toIter_substTop (b : SSA.Tm S ε (B :: Γ) C) (v : SSA.Tm S .pure (A :: Γ) B) :
    toIter (b.substTop v) = (toIter b).underBinder.instantiate (toIter v) := by
  rw [SSA.Tm.substTop, toIter_subst, Tm.instantiate, Tm.underBinder, Tm.bsubst_rename]
  apply Tm.bsubst_congr
  intro i
  obtain ⟨_, x, rfl⟩ := index_surjective (Γ := B :: Γ) i
  rw [substitution_index]
  cases x <;> rfl

theorem toIter_pure (a : SSA.Tm S .pure Γ A) : Pure false (toIter a) := by
  induction Γ, A, a using SSA.Tm.up.induct <;> simp only [toIter] <;> constructor <;> first | assumption | rfl

theorem toIter_wk₁ (a : SSA.Tm S ε (A :: Γ) B) :
    toIter (a.wk₁ (C := C)) = (toIter a).underBinder := by
  rw [SSA.Tm.wk₁, toIter_ren, renMap_lift, renMap_wk]
  rfl

theorem toIter_wk₁₂ {D : S.Ty} (a : SSA.Tm S ε (A :: Γ) B) :
    toIter (a.wk₁₂ (C := C) (D := D)) = (toIter a).underBinder.underBinder := by
  rw [SSA.Tm.wk₁₂, toIter_ren, Tm.underBinder, Tm.underBinder, Tm.rename_comp]
  apply Tm.rename_congr
  intro i
  obtain ⟨_, x, rfl⟩ := index_surjective (Γ := A :: Γ) i
  rw [renMap_index]
  cases x <;> rfl

theorem toIter_wk₂ {D : S.Ty} (a : SSA.Tm S ε (B :: A :: Γ) C) :
    toIter (a.ren (SSA.Ren.wk (A := D)).lift.lift) = (toIter a).underTwoBinders := by
  rw [toIter_ren, Tm.underTwoBinders]
  apply Tm.rename_congr
  intro i
  obtain ⟨_, x, rfl⟩ := index_surjective (Γ := B :: A :: Γ) i
  rw [renMap_index]
  cases x with
  | z => rfl
  | s x => cases x <;> rfl

theorem renMap_typed (ρ : SSA.Ren Γ Δ) : (context Γ).Ren (context Δ) (renMap ρ) := by
  intro i
  obtain ⟨_, x, rfl⟩ := index_surjective i
  rw [renMap_index, lookup_index, lookup_index]

theorem substitution_typed (σ : SSA.Subst Γ Δ) :
    PureTypedSubst false (Γ := .nil) (context Γ) (context Δ) (substitution σ) := by
  constructor
  · intro i
    obtain ⟨_, x, rfl⟩ := index_surjective i
    rw [substitution_index, lookup_index]
    exact (derivation (σ x)).toHasType
  · intro i
    obtain ⟨_, x, rfl⟩ := index_surjective i
    rw [substitution_index]
    exact toIter_pure _

end Silmaril.Calculi.SSABridge.Proofs
