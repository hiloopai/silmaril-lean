module

public import Silmaril.SSA.KrishnaswamiCAS.Sig.ToLabSubst.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Sig.ETmSubst.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Sig.ToLab.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Sig.ToLabSubst

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Sig/ToLabSubst.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

namespace ETm

variable {S : Sig} {𝒩 : S.ThrDes} {Γ Δ : Ctx S} {L L₀ : S.LTy} {P : S.CTy} {A B A' : S.Ty}

local notation "S⁺" => 𝒩.withThr

@[simp] theorem stopLbl_ren (ρ : Ren (S := S⁺) Γ Δ) :
    (stopLbl (𝒩 := 𝒩) (Γ := Γ) (L := L)).ren ρ = stopLbl :=
  proof_stopLbl_ren ρ

@[simp] theorem stopLbl_subst (σ : Subst (S := S⁺) Γ Δ) :
    (stopLbl (𝒩 := 𝒩) (Γ := Γ) (L := L)).subst σ = stopLbl :=
  proof_stopLbl_subst σ

@[simp] theorem stopLbl_ssubst (θ : LTm S⁺ Γ L₀ (.lab L)) :
    (stopLbl (𝒩 := 𝒩) (Γ := Γ) (L := L)).ssubst θ = stopLbl :=
  proof_stopLbl_ssubst θ

/-- **The translation commutes with renaming.** -/
theorem toLab_ren (e : ETm 𝒩 Γ L P) {ρ : Ren Γ Δ} {ρ' : Ren (S := S⁺) Γ Δ}
    (H : Ren.OverL ρ ρ') : (e.ren ρ).toLab = e.toLab.ren ρ' :=
  proof_toLab_ren e H

theorem toLab_wk (e : ETm 𝒩 Γ L P) :
    (e.wk (B := B)).toLab = LTm.wk (S := S⁺) (B := B) e.toLab :=
  proof_toLab_wk e

/-- **The translation commutes with the substitution of values.** -/
theorem toLab_subst (e : ETm 𝒩 Γ L P) {σ : Subst Γ Δ} {σ' : Subst (S := S⁺) Γ Δ}
    (H : Subst.OverL σ σ') : (e.subst σ).toLab = e.toLab.subst σ' :=
  proof_toLab_subst e H

theorem toLab_subst₁ (e : ETm 𝒩 (A :: Γ) L P) (v : Tm S .pure Γ A) :
    (e.subst₁ v).toLab = LTm.subst₁ (S := S⁺) e.toLab v.lift :=
  toLab_subst e (Subst.OverL.id.cons v)

theorem toLab_subst₂ (e : ETm 𝒩 (B :: A :: Γ) L P) (v : Tm S .pure Γ A)
    (w : Tm S .pure Γ B) :
    (e.subst₂ v w).toLab = LTm.subst₂ (S := S⁺) e.toLab v.lift w.lift :=
  toLab_subst e ((Subst.OverL.id.cons v).cons w)

theorem toLab_substTop (e : ETm 𝒩 (A' :: Γ) L P) (v : Tm S .pure (A :: Γ) A') :
    (e.substTop v).toLab = LTm.substTop (S := S⁺) e.toLab v.lift :=
  toLab_subst e (Subst.OverL.wk.cons v)

theorem toLab_subst_pair (e : ETm 𝒩 (.prod A B :: Γ) L P) :
    (e.subst Subst.pair).toLab = LTm.subst (S := S⁺) Subst.pair e.toLab :=
  toLab_subst e Subst.OverL.pair

/-- **The translation commutes with the substitution for the stoup.** -/
theorem toLab_ssubst (e : ETm 𝒩 Γ L P) (θ : ETm 𝒩 Γ L₀ (.lab L)) :
    (e.ssubst θ).toLab = e.toLab.ssubst θ.toLab :=
  proof_toLab_ssubst e θ

/-- The translation of a pure term is pure. -/
theorem Pure.toLab {u : ETm 𝒩 Γ L P} (h : u.Pure) : u.toLab.Pure :=
  Pure.proof_toLab h

end ETm

end SSA.Designated
