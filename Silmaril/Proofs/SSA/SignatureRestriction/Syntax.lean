module

public import Silmaril.SSA.SignatureRestriction.Syntax.Defs

/-! Computational environments and ghost annotations along the signature map. -/

public section

namespace SSA.SignatureRestriction.Proofs

open Nom Designated.Ref
open SSA.Ref (TyDen EnvDen rebase)

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {s t : Sig} {B : s.BaseDes} {C : t.BaseDes} {N : s.ThrDes}
  (h : Sig.Hom s t) (I : Designated.Ref.Model 𝔸 C W)
  (hf : h.eop B.flip.op = C.flip.op) (hl : h.base B.loc = C.loc)

variable (T : ThrModel I.toInterpretation (h.thr N))
  {Γ : Ctx s} {ξ : Comp Γ} {L : s.LTy} {P : s.CTy}

local notation "I₀" => reduct h I hf hl
local notation "T₀" => threads h I hf hl T

open scoped ProdAlg

local notation "env" => envEq (𝔸 := 𝔸) h I.base
local notation "ty" => tyEq (𝔸 := 𝔸) h I.base

local notation "J" => I.restrict h B hf hl

private def rawThreads : ThrModel (J).toInterpretation N where
  tidN := ⟨T.tidN.of, T.tidN.nm, T.tidN.of_smul, T.tidN.nm_smul, T.tidN.nm_of⟩
  lckN := ⟨T.lckN.of, T.lckN.nm, T.lckN.of_smul, T.lckN.nm_smul, T.lckN.nm_of⟩
  Fml := T.Fml
  nomF := T.nomF
  sem := T.sem
  sem_smul := T.sem_smul
  lvl := T.lvl
  lvl_smul := T.lvl_smul

include T in
private theorem pure_val {A : s.Ty} (v : Tm s .pure Γ A) (γ : (I₀).env Γ) :
    I.val (v.map h) (elem (env Γ) γ) = elem (ty A) ((I₀).val v γ) := by
  erw [envElem, tyElem]
  -- Restating both interpretations on parts forgets the guard.
  have e := (rawThreads h I hf hl T).val_eq v γ
  exact (I.val_map h B hf hl v γ).trans (congrArg _ (e.symm.trans ((T₀).val_eq v γ)))

private theorem cast_cons {Δ Θ : Ctx t} (e : Δ = Θ) {A : t.Ty} (γ : I.env Δ) (a : I.ty A) :
    (congrArg (List.cons A) e ▸ ((γ, a) : I.env (A :: Δ)) : I.env (A :: Θ)) =
      ((e ▸ γ : I.env Θ), a) := by cases e; rfl

private theorem cenv_map (ξ : Comp Γ) (γ : (I₀).env Γ) :
    I.cenv (mark h ξ) (elem (env Γ) γ) =
      (mark_ctx h ξ ▸ elem (env ξ.ctx) ((I₀).cenv ξ γ) : I.env (mark h ξ).ctx) := by
  induction ξ with
  | nil => rfl
  | @c Γ A ξ ih =>
    rcases γ with ⟨γ, a⟩
    simp only [mark]
    erw [elem_pair (env Γ) (ty A), Interpretation.cenv_c, Interpretation.cenv_c,
      elem_pair (env ξ.ctx) (ty A), cast_cons, ih]
  | @g Γ A ξ ih =>
    rcases γ with ⟨γ, a⟩
    simp only [mark]
    erw [elem_pair (env Γ) (ty A), Interpretation.cenv_g, Interpretation.cenv_g]
    exact ih γ

private theorem val_cast {Δ Θ : Ctx t} {A : t.Ty} (e : Δ = Θ)
    (v : Tm t .pure Δ A) (γ : I.env Δ) :
    I.val (e ▸ v : Tm t .pure Θ A) (e ▸ γ : I.env Θ) = I.val v γ := by cases e; rfl

include T in
theorem value_den {A : s.Ty} (v : Tm s .pure ξ.ctx A) (γ : (I₀).env Γ) :
    I.val (value h (ξ := ξ) v).lg (elem (env Γ) γ) = elem (ty A) ((I₀).val v.lg γ) := by
  rw [Interpretation.val_lg, Interpretation.val_lg, cenv_map h I hf hl]
  unfold value
  erw [val_cast]
  exact pure_val h I hf hl T v _

theorem family_den {A : s.Ty} (H : Assn (I₀).toInterpretation (A :: Γ)) (γ : (I₀).env Γ) :
    (assertion h I hf hl H).fam (elem (env Γ) γ) = family (ty A) (H.fam γ) := by
  apply Fam.ext
  funext a
  erw [family_sat]
  change H.sat (elem (env (A :: Γ)).symm (elem (env Γ) γ, a)) = _
  erw [elem_pair (env Γ).symm (ty A).symm, elem_inv]
  rfl

end SSA.SignatureRestriction.Proofs
