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

theorem env_inverse (γ : (I₀).env Γ) :
    (restriction h I hf hl).env Γ (elem (env Γ) γ) = γ := by
  erw [envElem]
  exact (restriction h I hf hl).env_left γ

include T in
theorem value_den {A : s.Ty} (v : Tm s .pure ξ.ctx A) (γ : (I₀).env Γ) :
    I.val (SignatureTransport.value h ξ v).lg (elem (env Γ) γ) = elem (ty A) ((I₀).val v.lg γ) := by
  rw [← SignatureTransport.value_lg]
  have e := (restriction h I hf hl).eval T v.lg (elem (env Γ) γ)
  erw [env_inverse h I hf hl] at e
  erw [tyElem, ← e, TyDen.toMap_ofMap]

theorem family_den {A : s.Ty} (H : Assn (I₀).toInterpretation (A :: Γ)) (γ : (I₀).env Γ) :
    ((annotations h I hf hl T).plain H).fam (elem (env Γ) γ) = family (ty A) (H.fam γ) := by
  apply Fam.ext
  funext a
  obtain ⟨x, rfl⟩ := (elem_bijective (ty A)).2 a
  erw [family_sat, elem_inv]
  change H.sat ((restriction h I hf hl).env (A :: Γ) (elem (env Γ) γ, elem (ty A) x)) = _
  erw [← elem_pair (env Γ) (ty A), env_inverse h I hf hl]
  rfl

end SSA.SignatureRestriction.Proofs
