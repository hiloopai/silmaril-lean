module

public import Silmaril.Raw.SSA.Isotope.LetIter.LocallyNameless.Equiv
public import Silmaril.Raw.SSA.Isotope.LetIter.LocallyNameless.TheorySubstitution
public import Silmaril.SSA.Isotope.LetIter.Regroup.Defs

/-! # Proofs: regrouping a two-phase loop into one request per step -/

public section

namespace Silmaril.Isotope.LetIter.LocallyNameless.Regroup

open Silmaril (coprod)

variable {τ : Type} [TypeFormers τ] {ν Φ ε : Type} [DecidableEq ν] [HasTy Φ τ] [HasEff Φ ε] {pe : ε}
  {Γ : Isotope.Ctx ν τ}

local notation "Eq'" => Equiv pe Γ

omit [DecidableEq ν] in
/-- `underBinder` is renaming by `up Fin.succ`. -/
theorem underBinder_eq {n : Nat} (t : Tm ν Φ (n + 1)) : Tm.underBinder t = Tm.rename (Tm.up Fin.succ) t := rfl

omit [DecidableEq ν] in
/-- Weakening twice under the top binder. -/
theorem underBinder_case_bv {n : Nat} (X Y : Tm ν Φ (n + 1)) :
    Tm.underBinder (Tm.case (.bv 0) (Tm.underBinder X) (Tm.underBinder Y)) =
      Tm.case (.bv 0) (Tm.underBinder (Tm.underBinder X)) (Tm.underBinder (Tm.underBinder Y)) := by
  simp only [underBinder_eq, Tm.rename]
  refine congrArg₂ (Tm.case _) ?_ ?_ <;>
    exact (Tm.rename_underBinder Fin.succ _)

omit [DecidableEq ν] in
@[simp] theorem underBinder_inr_bv {n : Nat} :
    Tm.underBinder (.inr (.bv (0 : Fin (n + 1))) : Tm ν Φ (n + 1)) = .inr (.bv 0) := rfl

omit [DecidableEq ν] in
@[simp] theorem underBinder_bv {n : Nat} :
    Tm.underBinder (.bv (0 : Fin (n + 1)) : Tm ν Φ (n + 1)) = .bv 0 := rfl

/-- **Case of case.** -/
theorem case_case {n : Nat} {β : BoundCtx τ n} {A B C D T : τ} {e : Tm ν Φ n} {l r L R : Tm ν Φ (n + 1)}
    (he : HasType Φ Γ β e (coprod A B)) (hl : HasType Φ Γ (β.snoc A) l (coprod C D))
    (hr : HasType Φ Γ (β.snoc B) r (coprod C D)) (hL : HasType Φ Γ (β.snoc C) L T)
    (hR : HasType Φ Γ (β.snoc D) R T) :
    Eq' β (.case (.case e l r) L R)
      (.case e (.case l (Tm.underBinder L) (Tm.underBinder R)) (.case r (Tm.underBinder L) (Tm.underBinder R))) T := by
  have hd : HasType Φ Γ (β.snoc (coprod C D)) (.case (.bv 0) (Tm.underBinder L) (Tm.underBinder R)) T :=
    .case .bv hL.underBinder hR.underBinder
  have e₁ := Equiv.bindCase (pureEff := pe) (.case he hl hr) hL hR
  have e₂ := Equiv.bindLetCase (pureEff := pe) he hl hr hd
  rw [underBinder_case_bv] at e₂
  have e₃ := Equiv.bindCase (pureEff := pe) hl hL.underBinder hR.underBinder
  have e₄ := Equiv.bindCase (pureEff := pe) hr hL.underBinder hR.underBinder
  exact e₁.trans (e₂.trans (.case (.refl he) e₃.symm e₄.symm))

/-- A case on a pure `inl` value substitutes it. -/
theorem case_inl {n : Nat} {β : BoundCtx τ n} {A B T : τ} {v : Tm ν Φ n} {l r : Tm ν Φ (n + 1)}
    (hp : Pure pe v) (hv : HasType Φ Γ β v A) (hl : HasType Φ Γ (β.snoc A) l T)
    (hr : HasType Φ Γ (β.snoc B) r T) :
    Eq' β (.case (.inl v) l r) (Tm.instantiate l v) T :=
  (Equiv.caseBetaL hv hl hr).trans (Equiv.letBeta hp hv hl)

/-- A case on a pure `inr` value substitutes it. -/
theorem case_inr {n : Nat} {β : BoundCtx τ n} {A B T : τ} {v : Tm ν Φ n} {l r : Tm ν Φ (n + 1)}
    (hp : Pure pe v) (hv : HasType Φ Γ β v B) (hl : HasType Φ Γ (β.snoc A) l T)
    (hr : HasType Φ Γ (β.snoc B) r T) :
    Eq' β (.case (.inr v) l r) (Tm.instantiate r v) T :=
  (Equiv.caseBetaR hv hl hr).trans (Equiv.letBeta hp hv hr)

omit [DecidableEq ν] in
@[simp] theorem rename_pl {m k : Nat} (ρ : Fin m → Fin k) (v : Tm ν Φ m) (p : Tm ν Φ 1) :
    Tm.rename ρ (pl v p) = pl (Tm.rename ρ v) p := by
  unfold pl
  rw [Tm.rename_bsubst]

omit [DecidableEq ν] in
@[simp] theorem bsubst_pl {m k : Nat} (σ : Fin m → Tm ν Φ k) (v : Tm ν Φ m) (p : Tm ν Φ 1) :
    Tm.bsubst σ (pl v p) = pl (Tm.bsubst σ v) p := by
  unfold pl
  rw [Tm.bsubst_comp]

omit [DecidableEq ν] in
theorem pl_bv_zero (p : Tm ν Φ 1) : pl (.bv 0) p = p := by
  unfold pl
  rw [show (fun _ : Fin 1 => (Tm.bv 0 : Tm ν Φ 1)) = Tm.bv from funext fun i => by
    rw [Fin.fin_one_eq_zero i]]
  exact Tm.bsubst_id p

theorem pl_hasType {m : Nat} {β : BoundCtx τ m} {A T : τ} {v : Tm ν Φ m} {p : Tm ν Φ 1}
    (hv : HasType Φ Γ β v A) (hp : HasType Φ Γ ((BoundCtx.nil : BoundCtx τ 0).snoc A) p T) :
    HasType Φ Γ β (pl v p) T :=
  HasType.bsubst (σ := fun _ => v) (fun i => by rw [Fin.fin_one_eq_zero i]; exact hv) hp

section Templates

variable (p₁ p₂ : Tm ν Φ 1)

/-- Both phases, then re-entry in phase 1. -/
def Cg {m : Nat} (v : Tm ν Φ m) : Tm ν Φ m := .case (body2 p₁ p₂ v) (.inl (.bv 0)) (.inr (.inl (.bv 0)))
/-- Both phases from `S`, phase 2 alone from `M`. -/
def gT {m : Nat} (v : Tm ν Φ m) : Tm ν Φ m := .case v (Cg p₁ p₂ (.bv 0)) (Dt p₂ (.bv 0))
/-- Phase 1 as an inner-loop step. -/
def F1 {m : Nat} (v : Tm ν Φ m) : Tm ν Φ m := .case (pl v p₁) (.inl (.inl (.bv 0))) (.inr (.inr (.bv 0)))
/-- Phase 2 as an outer-loop step. -/
def F2 {m : Nat} (v : Tm ν Φ m) : Tm ν Φ m := .case (pl v p₂) (.inl (.inl (.bv 0))) (.inl (.inr (.inl (.bv 0))))
/-- The codiagonal body. -/
def FT {m : Nat} (v : Tm ν Φ m) : Tm ν Φ m := .case v (F1 p₁ (.bv 0)) (F2 p₂ (.bv 0))

omit [DecidableEq ν]

@[simp] theorem rename_C1 {m k : Nat} (ρ : Fin m → Fin k) (v : Tm ν Φ m) :
    Tm.rename ρ (C1 p₁ v) = C1 p₁ (Tm.rename ρ v) := by simp [C1, Tm.rename, Tm.up]
@[simp] theorem rename_Dt {m k : Nat} (ρ : Fin m → Fin k) (v : Tm ν Φ m) :
    Tm.rename ρ (Dt p₂ v) = Dt p₂ (Tm.rename ρ v) := by simp [Dt, Tm.rename, Tm.up]
@[simp] theorem rename_body1 {m k : Nat} (ρ : Fin m → Fin k) (v : Tm ν Φ m) :
    Tm.rename ρ (body1 p₁ p₂ v) = body1 p₁ p₂ (Tm.rename ρ v) := by simp [body1, Tm.rename, Tm.up]
@[simp] theorem rename_body2 {m k : Nat} (ρ : Fin m → Fin k) (v : Tm ν Φ m) :
    Tm.rename ρ (body2 p₁ p₂ v) = body2 p₁ p₂ (Tm.rename ρ v) := by simp [body2, Tm.rename, Tm.up]
@[simp] theorem rename_Cg {m k : Nat} (ρ : Fin m → Fin k) (v : Tm ν Φ m) :
    Tm.rename ρ (Cg p₁ p₂ v) = Cg p₁ p₂ (Tm.rename ρ v) := by simp [Cg, Tm.rename, Tm.up]
@[simp] theorem rename_gT {m k : Nat} (ρ : Fin m → Fin k) (v : Tm ν Φ m) :
    Tm.rename ρ (gT p₁ p₂ v) = gT p₁ p₂ (Tm.rename ρ v) := by simp [gT, Tm.rename, Tm.up]
@[simp] theorem rename_F1 {m k : Nat} (ρ : Fin m → Fin k) (v : Tm ν Φ m) :
    Tm.rename ρ (F1 p₁ v) = F1 p₁ (Tm.rename ρ v) := by simp [F1, Tm.rename, Tm.up]
@[simp] theorem rename_F2 {m k : Nat} (ρ : Fin m → Fin k) (v : Tm ν Φ m) :
    Tm.rename ρ (F2 p₂ v) = F2 p₂ (Tm.rename ρ v) := by simp [F2, Tm.rename, Tm.up]
@[simp] theorem rename_FT {m k : Nat} (ρ : Fin m → Fin k) (v : Tm ν Φ m) :
    Tm.rename ρ (FT p₁ p₂ v) = FT p₁ p₂ (Tm.rename ρ v) := by simp [FT, Tm.rename, Tm.up]

@[simp] theorem bsubst_C1 {m k : Nat} (σ : Fin m → Tm ν Φ k) (v : Tm ν Φ m) :
    Tm.bsubst σ (C1 p₁ v) = C1 p₁ (Tm.bsubst σ v) := by simp [C1, Tm.bsubst, Tm.upSub]
@[simp] theorem bsubst_Dt {m k : Nat} (σ : Fin m → Tm ν Φ k) (v : Tm ν Φ m) :
    Tm.bsubst σ (Dt p₂ v) = Dt p₂ (Tm.bsubst σ v) := by simp [Dt, Tm.bsubst, Tm.upSub]
@[simp] theorem bsubst_body1 {m k : Nat} (σ : Fin m → Tm ν Φ k) (v : Tm ν Φ m) :
    Tm.bsubst σ (body1 p₁ p₂ v) = body1 p₁ p₂ (Tm.bsubst σ v) := by simp [body1, Tm.bsubst, Tm.upSub]
@[simp] theorem bsubst_body2 {m k : Nat} (σ : Fin m → Tm ν Φ k) (v : Tm ν Φ m) :
    Tm.bsubst σ (body2 p₁ p₂ v) = body2 p₁ p₂ (Tm.bsubst σ v) := by simp [body2, Tm.bsubst, Tm.upSub]
@[simp] theorem bsubst_Cg {m k : Nat} (σ : Fin m → Tm ν Φ k) (v : Tm ν Φ m) :
    Tm.bsubst σ (Cg p₁ p₂ v) = Cg p₁ p₂ (Tm.bsubst σ v) := by simp [Cg, Tm.bsubst, Tm.upSub]
@[simp] theorem bsubst_gT {m k : Nat} (σ : Fin m → Tm ν Φ k) (v : Tm ν Φ m) :
    Tm.bsubst σ (gT p₁ p₂ v) = gT p₁ p₂ (Tm.bsubst σ v) := by simp [gT, Tm.bsubst, Tm.upSub]
@[simp] theorem bsubst_F1 {m k : Nat} (σ : Fin m → Tm ν Φ k) (v : Tm ν Φ m) :
    Tm.bsubst σ (F1 p₁ v) = F1 p₁ (Tm.bsubst σ v) := by simp [F1, Tm.bsubst, Tm.upSub]
@[simp] theorem bsubst_F2 {m k : Nat} (σ : Fin m → Tm ν Φ k) (v : Tm ν Φ m) :
    Tm.bsubst σ (F2 p₂ v) = F2 p₂ (Tm.bsubst σ v) := by simp [F2, Tm.bsubst, Tm.upSub]
@[simp] theorem bsubst_FT {m k : Nat} (σ : Fin m → Tm ν Φ k) (v : Tm ν Φ m) :
    Tm.bsubst σ (FT p₁ p₂ v) = FT p₁ p₂ (Tm.bsubst σ v) := by simp [FT, Tm.bsubst, Tm.upSub]

theorem underBinder_FT {n : Nat} :
    Tm.underBinder (FT p₁ p₂ (.bv (0 : Fin (n + 1)))) = FT p₁ p₂ (.bv 0) := by
  rw [underBinder_eq, rename_FT]
  rfl

/-- The inner loop, read at the newest variable. -/
abbrev Jt (p₁ p₂ : Tm ν Φ 1) {n : Nat} : Tm ν Φ (n + 1) := .iter (.bv 0) (FT p₁ p₂ (.bv 0))

@[simp] theorem underBinder_inl_bv {n : Nat} :
    Tm.underBinder (.inl (.bv (0 : Fin (n + 1))) : Tm ν Φ (n + 1)) = .inl (.bv 0) := rfl

@[simp] theorem underBinder_inr_inl_bv {n : Nat} :
    Tm.underBinder (.inr (.inl (.bv (0 : Fin (n + 1)))) : Tm ν Φ (n + 1)) = .inr (.inl (.bv 0)) := rfl

theorem underBinder_Jt {n : Nat} : Tm.underBinder (Jt p₁ p₂ (n := n)) = Jt p₁ p₂ := by
  simp [underBinder_eq, Tm.rename, Tm.up]

end Templates

section Typing

variable {p₁ p₂ : Tm ν Φ 1} {S M B : τ}
  (hp₁ : HasType Φ Γ ((BoundCtx.nil : BoundCtx τ 0).snoc S) p₁ (coprod B M))
  (hp₂ : HasType Φ Γ ((BoundCtx.nil : BoundCtx τ 0).snoc M) p₂ (coprod B S))
include hp₁ hp₂

variable {m : Nat} {β : BoundCtx τ m}

omit hp₂ in
theorem C1_hasType {v : Tm ν Φ m} (hv : HasType Φ Γ β v S) :
    HasType Φ Γ β (C1 p₁ v) (coprod B (coprod S M)) :=
  .case (pl_hasType hv hp₁) (.inl .bv) (.inr (.inr .bv))

omit hp₁ in
theorem Dt_hasType {v : Tm ν Φ m} (hv : HasType Φ Γ β v M) :
    HasType Φ Γ β (Dt p₂ v) (coprod B (coprod S M)) :=
  .case (pl_hasType hv hp₂) (.inl .bv) (.inr (.inl .bv))

theorem body1_hasType {v : Tm ν Φ m} (hv : HasType Φ Γ β v (coprod S M)) :
    HasType Φ Γ β (body1 p₁ p₂ v) (coprod B (coprod S M)) :=
  .case hv (C1_hasType hp₁ .bv) (Dt_hasType hp₂ .bv)

theorem body2_hasType {v : Tm ν Φ m} (hv : HasType Φ Γ β v S) :
    HasType Φ Γ β (body2 p₁ p₂ v) (coprod B S) :=
  .case (pl_hasType hv hp₁) (.inl .bv) (pl_hasType .bv hp₂)

theorem Cg_hasType {v : Tm ν Φ m} (hv : HasType Φ Γ β v S) :
    HasType Φ Γ β (Cg p₁ p₂ v) (coprod B (coprod S M)) :=
  .case (body2_hasType hp₁ hp₂ hv) (.inl .bv) (.inr (.inl .bv))

theorem gT_hasType {v : Tm ν Φ m} (hv : HasType Φ Γ β v (coprod S M)) :
    HasType Φ Γ β (gT p₁ p₂ v) (coprod B (coprod S M)) :=
  .case hv (Cg_hasType hp₁ hp₂ .bv) (Dt_hasType hp₂ .bv)

omit hp₂ in
theorem F1_hasType {v : Tm ν Φ m} (hv : HasType Φ Γ β v S) :
    HasType Φ Γ β (F1 p₁ v) (coprod (coprod B (coprod S M)) (coprod S M)) :=
  .case (pl_hasType hv hp₁) (.inl (.inl .bv)) (.inr (.inr .bv))

omit hp₁ in
theorem F2_hasType {v : Tm ν Φ m} (hv : HasType Φ Γ β v M) :
    HasType Φ Γ β (F2 p₂ v) (coprod (coprod B (coprod S M)) (coprod S M)) :=
  .case (pl_hasType hv hp₂) (.inl (.inl .bv)) (.inl (.inr (.inl .bv)))

theorem FT_hasType {v : Tm ν Φ m} (hv : HasType Φ Γ β v (coprod S M)) :
    HasType Φ Γ β (FT p₁ p₂ v) (coprod (coprod B (coprod S M)) (coprod S M)) :=
  .case hv (F1_hasType hp₁ .bv) (F2_hasType hp₂ .bv)

/-- **Flattening.** The codiagonal flattening of `FT` is the phase-split body. -/
theorem flatten_FT :
    Eq' (β.snoc (coprod S M)) (.case (FT p₁ p₂ (.bv 0)) (.bv 0) (.inr (.bv 0))) (body1 p₁ p₂ (.bv 0))
      (coprod B (coprod S M)) := by
  have hL : HasType Φ Γ ((β.snoc (coprod S M)).snoc (coprod B (coprod S M))) (.bv 0) (coprod B (coprod S M)) := .bv
  have hR : HasType Φ Γ ((β.snoc (coprod S M)).snoc (coprod S M)) (.inr (.bv 0)) (coprod B (coprod S M)) :=
    .inr .bv
  have hx : HasType Φ Γ (β.snoc (coprod S M)) (.bv 0) (coprod S M) := .bv
  have e₁ := case_case (pe := pe) hx (F1_hasType hp₁ (.bv (ι := 0))) (F2_hasType hp₂ (.bv (ι := 0))) hL hR
  simp only [underBinder_inr_bv, underBinder_bv] at e₁
  refine e₁.trans (.case (.refl hx) ?_ ?_)
  · -- phase 1
    have hL' : HasType Φ Γ (((β.snoc (coprod S M)).snoc S).snoc (coprod B (coprod S M))) (.bv 0)
        (coprod B (coprod S M)) := .bv
    have hR' : HasType Φ Γ (((β.snoc (coprod S M)).snoc S).snoc (coprod S M)) (.inr (.bv 0))
        (coprod B (coprod S M)) := .inr .bv
    have he₁ : HasType Φ Γ ((β.snoc (coprod S M)).snoc S) (pl (.bv 0) p₁) (coprod B M) := pl_hasType .bv hp₁
    have hl₁ : HasType Φ Γ (((β.snoc (coprod S M)).snoc S).snoc B) (.inl (.inl (.bv 0)))
        (coprod (coprod B (coprod S M)) (coprod S M)) := .inl (.inl .bv)
    have hr₁ : HasType Φ Γ (((β.snoc (coprod S M)).snoc S).snoc M) (.inr (.inr (.bv 0)))
        (coprod (coprod B (coprod S M)) (coprod S M)) := .inr (.inr .bv)
    have e₂ := case_case (pe := pe) he₁ hl₁ hr₁ hL' hR'
    simp only [underBinder_inr_bv, underBinder_bv] at e₂
    refine e₂.trans (.case (.refl he₁) ?_ ?_)
    · have hv : HasType Φ Γ (((β.snoc (coprod S M)).snoc S).snoc B) (.inl (.bv 0)) (coprod B (coprod S M)) := .inl .bv
      have hl : HasType Φ Γ ((((β.snoc (coprod S M)).snoc S).snoc B).snoc (coprod B (coprod S M))) (.bv 0)
          (coprod B (coprod S M)) := .bv
      have hr : HasType Φ Γ ((((β.snoc (coprod S M)).snoc S).snoc B).snoc (coprod S M)) (.inr (.bv 0))
          (coprod B (coprod S M)) := .inr .bv
      exact case_inl (.inl .bv) hv hl hr
    · have hv : HasType Φ Γ (((β.snoc (coprod S M)).snoc S).snoc M) (.inr (.bv 0)) (coprod S M) := .inr .bv
      have hl : HasType Φ Γ ((((β.snoc (coprod S M)).snoc S).snoc M).snoc (coprod B (coprod S M))) (.bv 0)
          (coprod B (coprod S M)) := .bv
      have hr : HasType Φ Γ ((((β.snoc (coprod S M)).snoc S).snoc M).snoc (coprod S M)) (.inr (.bv 0))
          (coprod B (coprod S M)) := .inr .bv
      exact case_inr (.inr .bv) hv hl hr
  · -- phase 2
    have hL' : HasType Φ Γ (((β.snoc (coprod S M)).snoc M).snoc (coprod B (coprod S M))) (.bv 0)
        (coprod B (coprod S M)) := .bv
    have hR' : HasType Φ Γ (((β.snoc (coprod S M)).snoc M).snoc (coprod S M)) (.inr (.bv 0))
        (coprod B (coprod S M)) := .inr .bv
    have he₂ : HasType Φ Γ ((β.snoc (coprod S M)).snoc M) (pl (.bv 0) p₂) (coprod B S) := pl_hasType .bv hp₂
    have hl₂ : HasType Φ Γ (((β.snoc (coprod S M)).snoc M).snoc B) (.inl (.inl (.bv 0)))
        (coprod (coprod B (coprod S M)) (coprod S M)) := .inl (.inl .bv)
    have hr₂ : HasType Φ Γ (((β.snoc (coprod S M)).snoc M).snoc S) (.inl (.inr (.inl (.bv 0))))
        (coprod (coprod B (coprod S M)) (coprod S M)) := .inl (.inr (.inl .bv))
    have e₂ := case_case (pe := pe) he₂ hl₂ hr₂ hL' hR'
    simp only [underBinder_inr_bv, underBinder_bv] at e₂
    refine e₂.trans (.case (.refl he₂) ?_ ?_)
    · have hv : HasType Φ Γ (((β.snoc (coprod S M)).snoc M).snoc B) (.inl (.bv 0)) (coprod B (coprod S M)) := .inl .bv
      have hl : HasType Φ Γ ((((β.snoc (coprod S M)).snoc M).snoc B).snoc (coprod B (coprod S M))) (.bv 0)
          (coprod B (coprod S M)) := .bv
      have hr : HasType Φ Γ ((((β.snoc (coprod S M)).snoc M).snoc B).snoc (coprod S M)) (.inr (.bv 0))
          (coprod B (coprod S M)) := .inr .bv
      exact case_inl (.inl .bv) hv hl hr
    · have hv : HasType Φ Γ (((β.snoc (coprod S M)).snoc M).snoc S) (.inr (.inl (.bv 0)))
        (coprod B (coprod S M)) := .inr (.inl .bv)
      have hl : HasType Φ Γ ((((β.snoc (coprod S M)).snoc M).snoc S).snoc (coprod B (coprod S M))) (.bv 0)
          (coprod B (coprod S M)) := .bv
      have hr : HasType Φ Γ ((((β.snoc (coprod S M)).snoc M).snoc S).snoc (coprod S M)) (.inr (.bv 0))
          (coprod B (coprod S M)) := .inr .bv
      exact case_inl (.inr (.inl .bv)) hv hl hr

theorem Jt_hasType {n : Nat} {β : BoundCtx τ n} :
    HasType Φ Γ (β.snoc (coprod S M)) (Jt p₁ p₂) (coprod B (coprod S M)) :=
  .iter .bv (FT_hasType hp₁ hp₂ .bv)

/-- Phase 2 never continues the inner loop. -/
theorem F2_exit {v : Tm ν Φ m} (hv : HasType Φ Γ β v M) :
    Eq' β (.case (F2 p₂ v) (.bv 0) (Jt p₁ p₂)) (Dt p₂ v) (coprod B (coprod S M)) := by
  have he₅ : HasType Φ Γ β (pl v p₂) (coprod B S) := pl_hasType hv hp₂
  have hl₅ : HasType Φ Γ (β.snoc B) (.inl (.inl (.bv 0))) (coprod (coprod B (coprod S M)) (coprod S M)) :=
    .inl (.inl .bv)
  have hr₅ : HasType Φ Γ (β.snoc S) (.inl (.inr (.inl (.bv 0)))) (coprod (coprod B (coprod S M)) (coprod S M)) :=
    .inl (.inr (.inl .bv))
  have e₅ := case_case (pe := pe) (L := .bv 0) (R := Jt p₁ p₂) he₅ hl₅ hr₅ .bv (Jt_hasType hp₁ hp₂)
  simp only [underBinder_bv, underBinder_Jt] at e₅
  have hJ' : HasType Φ Γ ((β.snoc B).snoc (coprod S M)) (Jt p₁ p₂) (coprod B (coprod S M)) := Jt_hasType hp₁ hp₂
  have hJ'' : HasType Φ Γ ((β.snoc S).snoc (coprod S M)) (Jt p₁ p₂) (coprod B (coprod S M)) := Jt_hasType hp₁ hp₂
  have hb₁ : HasType Φ Γ (β.snoc B) (.inl (.bv 0)) (coprod B (coprod S M)) := .inl .bv
  have hb₂ : HasType Φ Γ (β.snoc S) (.inr (.inl (.bv 0))) (coprod B (coprod S M)) := .inr (.inl .bv)
  have hbl : HasType Φ Γ ((β.snoc B).snoc (coprod B (coprod S M))) (.bv 0) (coprod B (coprod S M)) := .bv
  have hbl' : HasType Φ Γ ((β.snoc S).snoc (coprod B (coprod S M))) (.bv 0) (coprod B (coprod S M)) := .bv
  exact e₅.trans (.case (.refl he₅) (case_inl (.inl .bv) hb₁ hbl hJ') (case_inl (.inr (.inl .bv)) hb₂ hbl' hJ''))

/-- `Cg` reads phase 1, then the phase-2 step. -/
theorem Cg_eq {v : Tm ν Φ m} (hv : HasType Φ Γ β v S) :
    Eq' β (Cg p₁ p₂ v) (.case (pl v p₁) (.inl (.bv 0)) (Dt p₂ (.bv 0))) (coprod B (coprod S M)) := by
  have he : HasType Φ Γ β (pl v p₁) (coprod B M) := pl_hasType hv hp₁
  have hl : HasType Φ Γ (β.snoc B) (.inl (.bv 0)) (coprod B S) := .inl .bv
  have hr : HasType Φ Γ (β.snoc M) (pl (.bv 0) p₂) (coprod B S) := pl_hasType .bv hp₂
  have hL : HasType Φ Γ (β.snoc B) (.inl (.bv 0)) (coprod B (coprod S M)) := .inl .bv
  have hR : HasType Φ Γ (β.snoc S) (.inr (.inl (.bv 0))) (coprod B (coprod S M)) := .inr (.inl .bv)
  have e := case_case (pe := pe) he hl hr hL hR
  simp only [underBinder_inl_bv, underBinder_inr_inl_bv] at e
  have hL' : HasType Φ Γ ((β.snoc B).snoc B) (.inl (.bv 0)) (coprod B (coprod S M)) := .inl .bv
  have hR' : HasType Φ Γ ((β.snoc B).snoc S) (.inr (.inl (.bv 0))) (coprod B (coprod S M)) := .inr (.inl .bv)
  have hb : HasType Φ Γ (β.snoc B) (.bv 0) B := .bv
  exact e.trans (.case (.refl he) (case_inl .bv hb hL' hR') (.refl (Dt_hasType hp₂ .bv)))

/-- **Phase 2 alone.** Started in phase 2, the inner loop is one phase-2 step. -/
theorem iter_inr {v : Tm ν Φ m} (hpv : Pure pe v) (hv : HasType Φ Γ β v M) :
    Eq' β (.iter (.inr v) (FT p₁ p₂ (.bv 0))) (Dt p₂ v) (coprod B (coprod S M)) := by
  have hiv : HasType Φ Γ β (.inr v) (coprod S M) := .inr hv
  have e₁ := Equiv.fixpoint (pureEff := pe) hiv (FT_hasType hp₁ hp₂ (.bv (ι := 0)))
  simp only [underBinder_FT] at e₁
  have hbody : HasType Φ Γ (β.snoc (coprod S M))
      (.case (FT p₁ p₂ (.bv 0)) (.bv 0) (Jt p₁ p₂)) (coprod B (coprod S M)) :=
    .case (FT_hasType hp₁ hp₂ .bv) .bv (Jt_hasType hp₁ hp₂)
  have e₂ := Equiv.letBeta (pureEff := pe) (.inr hpv) hiv hbody
  have hinst : Tm.instantiate (.case (FT p₁ p₂ (.bv 0)) (.bv 0) (Jt p₁ p₂)) (.inr v) =
      .case (FT p₁ p₂ (.inr v)) (.bv 0) (Jt p₁ p₂) := by
    simp [Tm.instantiate, Tm.bsubst, Tm.upSub]
  rw [hinst] at e₂
  -- case on `inr v` selects phase 2
  have e₃ := case_case (pe := pe) (L := .bv 0) (R := Jt p₁ p₂) hiv
    (F1_hasType hp₁ (.bv (ι := 0))) (F2_hasType hp₂ (.bv (ι := 0))) .bv (Jt_hasType hp₁ hp₂)
  have hJ : Tm.underBinder (Jt p₁ p₂ (n := m)) = Jt p₁ p₂ := by
    simp [underBinder_eq, Tm.rename, Tm.up]
  simp only [underBinder_bv, hJ] at e₃
  have hl₃ : HasType Φ Γ ((β.snoc S)) (.case (F1 p₁ (.bv 0)) (.bv 0) (Jt p₁ p₂))
      (coprod B (coprod S M)) := .case (F1_hasType hp₁ .bv) .bv (Jt_hasType hp₁ hp₂)
  have hr₃ : HasType Φ Γ ((β.snoc M)) (.case (F2 p₂ (.bv 0)) (.bv 0) (Jt p₁ p₂))
      (coprod B (coprod S M)) := .case (F2_hasType hp₂ .bv) .bv (Jt_hasType hp₁ hp₂)
  have e₄ := case_inr (pe := pe) hpv hv hl₃ hr₃
  have hinst₄ : Tm.instantiate (.case (F2 p₂ (.bv 0)) (.bv 0) (Jt p₁ p₂)) v =
      .case (F2 p₂ v) (.bv 0) (Jt p₁ p₂) := by
    simp [Tm.instantiate, Tm.bsubst, Tm.upSub]
  rw [hinst₄] at e₄
  exact e₁.trans (e₂.trans (e₃.trans (e₄.trans (F2_exit hp₁ hp₂ hv))))

/-- **The inner loop is `g`.** From phase 1 it runs phase 1 then, on
continuation, phase 2 once; from phase 2 it runs phase 2 once. -/
theorem inner_iter :
    Eq' (β.snoc (coprod S M)) (Jt p₁ p₂) (gT p₁ p₂ (.bv 0)) (coprod B (coprod S M)) := by
  have hx : HasType Φ Γ (β.snoc (coprod S M)) (.bv 0) (coprod S M) := .bv
  have e₁ := Equiv.fixpoint (pureEff := pe) hx (FT_hasType hp₁ hp₂ (.bv (ι := 0)))
  simp only [underBinder_FT] at e₁
  have hbody : HasType Φ Γ ((β.snoc (coprod S M)).snoc (coprod S M))
      (.case (FT p₁ p₂ (.bv 0)) (.bv 0) (Jt p₁ p₂)) (coprod B (coprod S M)) :=
    .case (FT_hasType hp₁ hp₂ .bv) .bv (Jt_hasType hp₁ hp₂)
  have e₂ := Equiv.letBeta (pureEff := pe) .bv hx hbody
  have hinst : Tm.instantiate (.case (FT p₁ p₂ (.bv 0)) (.bv 0) (Jt p₁ p₂)) (.bv 0) =
      (.case (FT p₁ p₂ (.bv 0)) (.bv 0) (Jt p₁ p₂) : Tm ν Φ (m + 1)) := by
    simp [Tm.instantiate, Tm.bsubst, Tm.upSub]
  rw [hinst] at e₂
  have e₃ := case_case (pe := pe) (L := .bv 0) (R := Jt p₁ p₂) hx
    (F1_hasType hp₁ (.bv (ι := 0))) (F2_hasType hp₂ (.bv (ι := 0))) .bv (Jt_hasType hp₁ hp₂)
  simp only [underBinder_bv, underBinder_Jt] at e₃
  refine e₁.trans (e₂.trans (e₃.trans (.case (.refl hx) ?_ (F2_exit hp₁ hp₂ .bv))))
  -- phase 1: exit, or continue to phase 2 inside the inner loop
  have hs : HasType Φ Γ ((β.snoc (coprod S M)).snoc S) (.bv 0) S := .bv
  have he : HasType Φ Γ ((β.snoc (coprod S M)).snoc S) (pl (.bv 0) p₁) (coprod B M) := pl_hasType hs hp₁
  have hl : HasType Φ Γ (((β.snoc (coprod S M)).snoc S).snoc B) (.inl (.inl (.bv 0)))
      (coprod (coprod B (coprod S M)) (coprod S M)) := .inl (.inl .bv)
  have hr : HasType Φ Γ (((β.snoc (coprod S M)).snoc S).snoc M) (.inr (.inr (.bv 0)))
      (coprod (coprod B (coprod S M)) (coprod S M)) := .inr (.inr .bv)
  have e₄ := case_case (pe := pe) (L := .bv 0) (R := Jt p₁ p₂) he hl hr .bv (Jt_hasType hp₁ hp₂)
  simp only [underBinder_bv, underBinder_Jt] at e₄
  -- exit
  have hb : HasType Φ Γ (((β.snoc (coprod S M)).snoc S).snoc B) (.inl (.bv 0)) (coprod B (coprod S M)) := .inl .bv
  have hbl : HasType Φ Γ ((((β.snoc (coprod S M)).snoc S).snoc B).snoc (coprod B (coprod S M))) (.bv 0)
      (coprod B (coprod S M)) := .bv
  have hbr : HasType Φ Γ ((((β.snoc (coprod S M)).snoc S).snoc B).snoc (coprod S M)) (Jt p₁ p₂)
      (coprod B (coprod S M)) := Jt_hasType hp₁ hp₂
  have eL := case_inl (pe := pe) (.inl .bv) hb hbl hbr
  -- continue to phase 2
  have hm : HasType Φ Γ (((β.snoc (coprod S M)).snoc S).snoc M) (.inr (.bv 0)) (coprod S M) := .inr .bv
  have hml : HasType Φ Γ ((((β.snoc (coprod S M)).snoc S).snoc M).snoc (coprod B (coprod S M))) (.bv 0)
      (coprod B (coprod S M)) := .bv
  have hmr : HasType Φ Γ ((((β.snoc (coprod S M)).snoc S).snoc M).snoc (coprod S M)) (Jt p₁ p₂)
      (coprod B (coprod S M)) := Jt_hasType hp₁ hp₂
  have eR := case_inr (pe := pe) (.inr .bv) hm hml hmr
  have hJinst : Tm.instantiate (Jt p₁ p₂) (.inr (.bv 0)) =
      (.iter (.inr (.bv 0)) (FT p₁ p₂ (.bv 0)) : Tm ν Φ (m + 3)) := by
    simp [Tm.instantiate, Tm.bsubst, Tm.upSub]
  rw [hJinst] at eR
  have hm₀ : HasType Φ Γ (((β.snoc (coprod S M)).snoc S).snoc M) (.bv 0) M := .bv
  have eK := iter_inr (pe := pe) hp₁ hp₂ .bv hm₀
  exact e₄.trans ((Equiv.case (.refl he) eL (eR.trans eK)).trans (Cg_eq hp₁ hp₂ hs).symm)

/-- The uniformity square along `inl`. -/
theorem square :
    Eq' (β.snoc S) (.case (body2 p₁ p₂ (.bv 0)) (.inl (.bv 0)) (.inr (Tm.underBinder (.inl (.bv 0)))))
      (Tm.instantiate (Tm.underBinder (gT p₁ p₂ (.bv 0))) (.inl (.bv 0))) (coprod B (coprod S M)) := by
  have hu : Tm.underBinder (gT p₁ p₂ (.bv (0 : Fin (m + 1)))) = gT p₁ p₂ (.bv 0) := by
    rw [underBinder_eq, rename_gT]
    rfl
  rw [hu, underBinder_inl_bv]
  have hinst : Tm.instantiate (gT p₁ p₂ (.bv 0)) (.inl (.bv 0)) =
      (.case (.inl (.bv 0)) (Cg p₁ p₂ (.bv 0)) (Dt p₂ (.bv 0)) : Tm ν Φ (m + 1)) := by
    simp [Tm.instantiate, gT, Tm.bsubst, Tm.upSub]
  rw [hinst]
  have hs : HasType Φ Γ (β.snoc S) (.bv 0) S := .bv
  have hm₀ : HasType Φ Γ ((β.snoc S).snoc M) (.bv 0) M := .bv
  have hs₀ : HasType Φ Γ ((β.snoc S).snoc S) (.bv 0) S := .bv
  have e := (case_inl (pe := pe) .bv hs (Cg_hasType hp₁ hp₂ hs₀) (Dt_hasType hp₂ hm₀)).symm
  have hc : Tm.instantiate (Cg p₁ p₂ (.bv 0)) (.bv 0) = (Cg p₁ p₂ (.bv 0) : Tm ν Φ (m + 1)) := by
    simp [Tm.instantiate, Tm.bsubst]
  rw [hc] at e
  exact e

/-- **Regrouping.** A two-phase loop is its phase-split one-request loop. -/
theorem regroup {a : Tm ν Φ m} (ha : HasType Φ Γ β a S) :
    Eq' β (.iter a (body2 p₁ p₂ (.bv 0))) (.iter (.inl a) (body1 p₁ p₂ (.bv 0))) B := by
  have hh : HasType Φ Γ (β.snoc S) (.inl (.bv 0)) (coprod S M) := .inl .bv
  have eU := Equiv.uniformity (pureEff := pe) ha hh (.inl .bv) (body2_hasType hp₁ hp₂ .bv)
    (gT_hasType hp₁ hp₂ .bv) (square hp₁ hp₂)
  have hA : HasType Φ Γ β (.let₁ a (.inl (.bv 0))) (coprod S M) := .let₁ ha hh
  have eC := Equiv.codiagonal (pureEff := pe) hA (FT_hasType hp₁ hp₂ (.bv (ι := 0)))
  simp only [underBinder_FT] at eC
  have hl : HasType Φ Γ (β.snoc S) (.inl (.bv 0)) (coprod S M) := .inl .bv
  have hr : HasType Φ Γ (β.snoc M) (.inr (.bv 0)) (coprod S M) := .inr .bv
  have hia : HasType Φ Γ β (.inl a) (coprod S M) := .inl ha
  have eS : Eq' β (.let₁ a (.inl (.bv 0))) (.inl a) (coprod S M) :=
    (Equiv.caseBetaL ha hl hr).symm.trans (Equiv.caseEta hia)
  exact eU.trans ((Equiv.iter (.refl hA) (inner_iter hp₁ hp₂).symm).trans (eC.trans
    ((Equiv.iter (.refl hA) (flatten_FT hp₁ hp₂)).trans (Equiv.iter eS (.refl (body1_hasType hp₁ hp₂ .bv))))))

end Typing

end Silmaril.Isotope.LetIter.LocallyNameless.Regroup
