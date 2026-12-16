module

public import Silmaril.SSA.SignatureRestriction.Carriers.Defs

/-! Equality includes the nominal actions and finite supports. -/

public section

namespace SSA.SignatureRestriction.Proofs

open Nom Ref

variable {𝔸 W : Type} [DecidableEq 𝔸] [NomSepAlg 𝔸 W]

variable {s t : Sig} (h : Sig.Hom s t) (b : t.Base → Type) [∀ k, Nominal 𝔸 (b k)]

theorem tyEq (A : s.Ty) :
    tyObj (𝔸 := 𝔸) (rebase h.base b) A = tyObj b (h.ty A) := by
  induction A with
  | base _ | unit | zero => rfl
  | prod _ _ l r => exact congrArg₂ pairObj l r
  | sum _ _ l r => exact congrArg₂ sumObj l r

theorem envEq (Γ : Ctx s) :
    envObj (𝔸 := 𝔸) (rebase h.base b) Γ = envObj b (h.ctx Γ) := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih => exact congrArg₂ pairObj ih (tyEq (𝔸 := 𝔸) h b A)

theorem labEq (L : s.LTy) :
    tyObj (𝔸 := 𝔸) (rebase h.base b) L.erase = tyObj b (h.lty L).erase := by
  induction L with
  | arr A => exact tyEq h b A
  | prod _ _ l r => exact congrArg₂ sumObj l r
  | top => rfl

theorem tyElem (A : s.Ty) (a : TyDen (rebase h.base b) A) :
    elem (tyEq (𝔸 := 𝔸) h b A) a = TyDen.toMap h.base b A a := by
  induction A with
  | base _ | unit | zero => rfl
  | prod A B l r =>
    exact (elem_pair (tyEq (𝔸 := 𝔸) h b A) (tyEq (𝔸 := 𝔸) h b B) a.1 a.2).trans
      (congrArg₂ Prod.mk (l a.1) (r a.2))
  | sum A B l r =>
    cases a with
    | inl a => exact (elem_inl (tyEq (𝔸 := 𝔸) h b A) (tyEq (𝔸 := 𝔸) h b B) a).trans (congrArg Sum.inl (l a))
    | inr a => exact (elem_inr (tyEq (𝔸 := 𝔸) h b A) (tyEq (𝔸 := 𝔸) h b B) a).trans (congrArg Sum.inr (r a))

theorem envElem (Γ : Ctx s) (γ : EnvDen (rebase h.base b) Γ) :
    elem (envEq (𝔸 := 𝔸) h b Γ) γ = EnvDen.toMap h.base b Γ γ := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih =>
    exact (elem_pair (envEq (𝔸 := 𝔸) h b Γ) (tyEq (𝔸 := 𝔸) h b A) γ.1 γ.2).trans
      (congrArg₂ Prod.mk (ih γ.1) (tyElem h b A γ.2))

end SSA.SignatureRestriction.Proofs
