module

public import Silmaril.SSA.Krishnaswami.Trans.CSubst.Thms
public import Silmaril.SSA.Krishnaswami9BA.Sig.ETmSubst.Thms
public import Silmaril.SSA.KrishnaswamiCAS.Sig.ThrSigSubst.Thms
public import Silmaril.SSA.KrishnaswamiCAS.Sig.ToLab.Thms
import Silmaril.Proofs.SSA.KrishnaswamiCAS.Sig.ToLabSubst

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Sig/ToLabSubst.lean
   Revision bed92cca65c5cd18f093585f182c6932944f0ddc. See docs/ssa/ssa-v2/krishnaswami-cas.md. -/

/-!
# The translation to λ_lab commutes with the three substitutions (bridge.md 2.3)

* `LTm.wk₁_ren_lift_lift`, `LTm.wk₁_subst_lift_lift`: weakening under a binder against a renaming
  or a substitution under two.
* `ETm.stopLbl_ren`, `stopLbl_subst`, `stopLbl_ssubst`: the label term that stops is closed.
* `ETm.toLab_ren`, `ETm.toLab_subst`, `ETm.toLab_ssubst`: the translation commutes with renaming,
  with the substitution of values and with the substitution for the stoup; and the cases
  `toLab_wk`, `toLab_subst₁`, `toLab_subst₂`, `toLab_substTop`, `toLab_subst_pair`.
* `ETm.Pure.toLab`: the translation of a pure term is pure.
-/

@[expose] public section

namespace SSA

namespace LTm

variable {S : Sig} {Γ Δ : Ctx S} {L : S.LTy} {P : S.CTy} {A B : S.Ty}

/-- Weakening under a binder, then a renaming under two binders. -/
theorem wk₁_ren_lift_lift (t : LTm S (A :: Γ) L P) (ρ : Ren Γ Δ) :
    (t.wk₁ (C := B)).ren ρ.lift.lift = (t.ren ρ.lift).wk₁ :=
  proof_wk₁_ren_lift_lift t ρ

end LTm

namespace ETm

variable {S : Sig} {tid lck : S.Base} {Γ Δ : Ctx S} {L L₀ : S.LTy} {P : S.CTy} {A B A' : S.Ty}

local notation "S⁺" => Sig.withThr S tid lck

@[simp] theorem stopLbl_ren (ρ : Ren (S := S⁺) Γ Δ) :
    (stopLbl (tid := tid) (lck := lck) (Γ := Γ) (L := L)).ren ρ = stopLbl :=
  proof_stopLbl_ren ρ

@[simp] theorem stopLbl_subst (σ : Subst (S := S⁺) Γ Δ) :
    (stopLbl (tid := tid) (lck := lck) (Γ := Γ) (L := L)).subst σ = stopLbl :=
  proof_stopLbl_subst σ

@[simp] theorem stopLbl_ssubst (θ : LTm S⁺ Γ L₀ (.lab L)) :
    (stopLbl (tid := tid) (lck := lck) (Γ := Γ) (L := L)).ssubst θ = stopLbl :=
  proof_stopLbl_ssubst θ

/-- **The translation commutes with renaming.** -/
theorem toLab_ren (e : ETm S tid lck Γ L P) {ρ : Ren Γ Δ} {ρ' : Ren (S := S⁺) Γ Δ}
    (H : Ren.OverL ρ ρ') : (e.ren ρ).toLab = e.toLab.ren ρ' :=
  proof_toLab_ren e H

theorem toLab_wk (e : ETm S tid lck Γ L P) :
    (e.wk (B := B)).toLab = LTm.wk (S := S⁺) (B := B) e.toLab :=
  proof_toLab_wk e

/-- **The translation commutes with the substitution of values.** -/
theorem toLab_subst (e : ETm S tid lck Γ L P) {σ : Subst Γ Δ} {σ' : Subst (S := S⁺) Γ Δ}
    (H : Subst.OverL σ σ') : (e.subst σ).toLab = e.toLab.subst σ' :=
  proof_toLab_subst e H

theorem toLab_subst₁ (e : ETm S tid lck (A :: Γ) L P) (v : Tm S .pure Γ A) :
    (e.subst₁ v).toLab = LTm.subst₁ (S := S⁺) e.toLab v.lift :=
  toLab_subst e (Subst.OverL.id.cons v)

theorem toLab_subst₂ (e : ETm S tid lck (B :: A :: Γ) L P) (v : Tm S .pure Γ A)
    (w : Tm S .pure Γ B) :
    (e.subst₂ v w).toLab = LTm.subst₂ (S := S⁺) e.toLab v.lift w.lift :=
  toLab_subst e ((Subst.OverL.id.cons v).cons w)

theorem toLab_substTop (e : ETm S tid lck (A' :: Γ) L P) (v : Tm S .pure (A :: Γ) A') :
    (e.substTop v).toLab = LTm.substTop (S := S⁺) e.toLab v.lift :=
  toLab_subst e (Subst.OverL.wk.cons v)

theorem toLab_subst_pair (e : ETm S tid lck (.prod A B :: Γ) L P) :
    (e.subst Subst.pair).toLab = LTm.subst (S := S⁺) Subst.pair e.toLab :=
  toLab_subst e Subst.OverL.pair

/-- **The translation commutes with the substitution for the stoup.** -/
theorem toLab_ssubst (e : ETm S tid lck Γ L P) (θ : ETm S tid lck Γ L₀ (.lab L)) :
    (e.ssubst θ).toLab = e.toLab.ssubst θ.toLab :=
  proof_toLab_ssubst e θ

/-- The translation of a pure term is pure. -/
theorem Pure.toLab {u : ETm S tid lck Γ L P} (h : u.Pure) : u.toLab.Pure :=
  Pure.proof_toLab h

end ETm

end SSA
