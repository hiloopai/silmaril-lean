module

public import Silmaril.SSA.Krishnaswami.Conc.MetaTerm.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Subst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaTerm.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

namespace ModelD16

variable (I)

theorem proof_substEnv_ofRen {Γ Δ : Ctx S} (ρ : Ren Γ Δ) (δ : I.env Δ) :
    I.substEnv (Subst.ofRen ρ) δ = I.renEnv ρ δ :=
  I.env_ext fun A x => by
    rw [var_substEnv, var_renEnv]
    exact I.val_var (ρ x) δ

theorem proof_substEnv_comp {Γ Δ Θ : Ctx S} (σ : Subst Γ Δ) (τ : Subst Δ Θ) (θ : I.env Θ) :
    I.substEnv (σ.comp τ) θ = I.substEnv σ (I.substEnv τ θ) :=
  I.env_ext fun A x => by
    rw [var_substEnv, var_substEnv]
    exact I.val_subst (σ x) τ θ

end ModelD16

theorem AssnD16.proof_substS_ofRen {Γ Δ : Ctx S} (P : AssnD16 I Γ) (ρ : Ren Γ Δ) :
    P.substS (Subst.ofRen ρ) = P.ren ρ :=
  AssnD16.ext fun δ => by
    show P.sat (I.substEnv (Subst.ofRen ρ) δ) = P.sat (I.renEnv ρ δ)
    rw [I.proof_substEnv_ofRen]

theorem AssnD16.proof_substS_substS {Γ Δ Θ : Ctx S} (P : AssnD16 I Γ) (σ : Subst Γ Δ) (τ : Subst Δ Θ) :
    (P.substS σ).substS τ = P.substS (σ.comp τ) :=
  AssnD16.ext fun θ => by
    show P.sat (I.substEnv σ (I.substEnv τ θ)) = P.sat (I.substEnv (σ.comp τ) θ)
    rw [I.proof_substEnv_comp]

variable {T : ThrModelD16 I}

theorem FmlInD16.proof_ext' {Γ : Ctx S} {Q Q' : FmlInD16 T Γ} (h : ∀ γ, Q.at γ = Q'.at γ)
    (hl : Q.lv = Q'.lv) : Q = Q' := by
  cases Q
  cases Q'
  obtain rfl : _ = _ := funext h
  cases hl
  rfl

theorem FmlInD16.proof_subst_ofRen {Γ Δ : Ctx S} (Q : FmlInD16 T Γ) (ρ : Ren Γ Δ) :
    Q.subst (Subst.ofRen ρ) = Q.ren ρ :=
  FmlInD16.proof_ext' (fun δ => by
    show Q.at (I.substEnv (Subst.ofRen ρ) δ) = Q.at (I.renEnv ρ δ)
    rw [I.proof_substEnv_ofRen]) rfl

theorem FmlInD16.proof_subst_subst {Γ Δ Θ : Ctx S} (Q : FmlInD16 T Γ) (σ : Subst Γ Δ) (τ : Subst Δ Θ) :
    (Q.subst σ).subst τ = Q.subst (σ.comp τ) :=
  FmlInD16.proof_ext' (fun θ => by
    show Q.at (I.substEnv σ (I.substEnv τ θ)) = Q.at (I.substEnv (σ.comp τ) θ)
    rw [I.proof_substEnv_comp]) rfl

namespace CTmD16

theorem proof_subst_ofRen {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} (t : CTmD16 T Γ l P) (ρ : Ren Γ Δ) :
    t.subst (Subst.ofRen ρ) = t.ren ρ := by
  induction t generalizing Δ <;>
    simp_all [CTmD16.subst, CTmD16.ren, Subst.lift_ofRen, Tm.subst_ofRen, AssnD16.proof_substS_ofRen,
      FmlInD16.proof_subst_ofRen]

theorem proof_subst_subst {Γ Δ Θ : Ctx S} {l : S.LTy} {P : S.CTy} (t : CTmD16 T Γ l P) (σ : Subst Γ Δ)
    (τ : Subst Δ Θ) : (t.subst σ).subst τ = t.subst (σ.comp τ) := by
  induction t generalizing Δ Θ <;>
    simp_all [CTmD16.subst, Subst.lift_comp, Tm.subst_subst, AssnD16.proof_substS_substS,
      FmlInD16.proof_subst_subst]

theorem proof_wk_eq_subst {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {A : S.Ty} (t : CTmD16 T Γ l P) :
    t.wk (A := A) = t.subst (Subst.ofRen Ren.wk) :=
  (proof_subst_ofRen t Ren.wk).symm

theorem proof_subst_wk {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {A : S.Ty} (t : CTmD16 T Γ l P)
    (σ : Subst Γ Δ) : (t.wk (A := A)).subst σ.lift = (t.subst σ).wk := by
  rw [proof_wk_eq_subst, proof_wk_eq_subst, proof_subst_subst, proof_subst_subst]
  congr 1
  funext B x
  show ((σ x).wk : Tm S .pure (A :: Δ) B).up = (σ x).subst (Subst.ofRen Ren.wk)
  rw [Tm.up_pure, Tm.subst_ofRen]

theorem proof_subst_substTop {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {A A' : S.Ty}
    (r : CTmD16 T (A' :: Γ) l P) (h : Tm S .pure (A :: Γ) A') (σ : Subst Γ Δ) :
    (r.substTop h).subst σ.lift = (r.subst σ.lift).substTop (h.subst σ.lift) := by
  simp only [CTmD16.substTop, proof_subst_subst, Subst.lift_comp_cons, Subst.cons_comp]
  congr 2
  funext C x
  simp only [Subst.comp, Subst.wk, Subst.lift, Tm.subst, Tm.up_pure, Tm.subst_wk_eq]

theorem proof_subst_pair {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {A B : S.Ty}
    (r : CTmD16 T (.prod A B :: Γ) l P) (σ : Subst Γ Δ) :
    (r.subst Subst.pair).subst σ.lift.lift = (r.subst σ.lift).subst Subst.pair := by
  simp only [proof_subst_subst, Subst.pair, Subst.cons_comp, Subst.lift_comp_cons]
  congr 2
  · funext C x
    show ((σ x).wk.wk : Tm S .pure (B :: A :: Δ) C).up = (σ x).subst Subst.wk₂
    rw [Tm.up_pure, ← Tm.subst_wk_eq, ← Tm.subst_wk_eq, Tm.subst_subst]
    congr 1
    funext D y
    simp [Subst.comp, Subst.wk, Subst.wk₂, Tm.subst]
  · simp [Tm.subst, Subst.lift]
    rfl

end CTmD16

end Ref

end SSA
