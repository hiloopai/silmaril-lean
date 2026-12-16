module

public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaTerm.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Subst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaTerm.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W}

namespace Interpretation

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

end Interpretation

theorem Assn.proof_substS_ofRen {Γ Δ : Ctx S} (P : Assn I Γ) (ρ : Ren Γ Δ) :
    P.substS (Subst.ofRen ρ) = P.ren ρ :=
  Assn.ext fun δ => by
    show P.sat (I.substEnv (Subst.ofRen ρ) δ) = P.sat (I.renEnv ρ δ)
    rw [I.proof_substEnv_ofRen]

theorem Assn.proof_substS_substS {Γ Δ Θ : Ctx S} (P : Assn I Γ) (σ : Subst Γ Δ) (τ : Subst Δ Θ) :
    (P.substS σ).substS τ = P.substS (σ.comp τ) :=
  Assn.ext fun θ => by
    show P.sat (I.substEnv σ (I.substEnv τ θ)) = P.sat (I.substEnv (σ.comp τ) θ)
    rw [I.proof_substEnv_comp]

variable {T : ThrModel I 𝒩}

theorem FmlIn.proof_ext' {Γ : Ctx S} {Q Q' : FmlIn T Γ} (h : ∀ γ, Q.at γ = Q'.at γ)
    (hl : Q.lv = Q'.lv) : Q = Q' := by
  cases Q
  cases Q'
  obtain rfl : _ = _ := funext h
  cases hl
  rfl

theorem FmlIn.proof_subst_ofRen {Γ Δ : Ctx S} (Q : FmlIn T Γ) (ρ : Ren Γ Δ) :
    Q.subst (Subst.ofRen ρ) = Q.ren ρ :=
  FmlIn.proof_ext' (fun δ => by
    show Q.at (I.substEnv (Subst.ofRen ρ) δ) = Q.at (I.renEnv ρ δ)
    rw [I.proof_substEnv_ofRen]) rfl

theorem FmlIn.proof_subst_subst {Γ Δ Θ : Ctx S} (Q : FmlIn T Γ) (σ : Subst Γ Δ) (τ : Subst Δ Θ) :
    (Q.subst σ).subst τ = Q.subst (σ.comp τ) :=
  FmlIn.proof_ext' (fun θ => by
    show Q.at (I.substEnv σ (I.substEnv τ θ)) = Q.at (I.substEnv (σ.comp τ) θ)
    rw [I.proof_substEnv_comp]) rfl

namespace CTm

theorem proof_subst_ofRen {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {l : S.LTy} {P : S.CTy}
    (t : CTm T Γ ξ l P) (ρ : MRen ξ ζ) : t.subst (MSubst.ofRen ρ) = t.ren ρ := by
  induction t generalizing Δ with
  | stoup => rfl
  | top => rfl
  | fst t ih => simp only [CTm.subst, CTm.ren, ih]
  | snd t ih => simp only [CTm.subst, CTm.ren, ih]
  | pair t s ih ih' => simp only [CTm.subst, CTm.ren, ih, ih']
  | lam r ih => simp only [CTm.subst, CTm.ren, MSubst.liftC_ofRen, ih]
  | fix s t ih ih' => simp only [CTm.subst, CTm.ren, ih, ih']
  | app t v ih => simp only [CTm.subst, CTm.ren, ih, MSubst.ofRen_val, Tm.subst_ofRen]
  | let_ v r ih =>
    simp only [CTm.subst, CTm.ren, MSubst.liftC_ofRen, ih, MSubst.ofRen_val, Tm.subst_ofRen]
  | op f v r ih =>
    simp only [CTm.subst, CTm.ren, MSubst.liftC_ofRen, ih, MSubst.ofRen_val, Tm.subst_ofRen]
  | letpair v r ih =>
    simp only [CTm.subst, CTm.ren, MSubst.liftC_ofRen, ih, MSubst.ofRen_val, Tm.subst_ofRen]
  | case v r₁ r₂ ih ih' =>
    simp only [CTm.subst, CTm.ren, MSubst.liftC_ofRen, ih, ih',
      MSubst.ofRen_val, Tm.subst_ofRen]
  | abort v => simp only [CTm.subst, CTm.ren, MSubst.ofRen_val, Tm.subst_ofRen]
  | slet t u ih ih' => simp only [CTm.subst, CTm.ren, ih, ih']
  | observe A P r ih =>
    simp only [CTm.subst, CTm.ren, MSubst.liftG_ofRen, ih,
      MSubst.ofRen_all, Subst.lift_ofRen, Assn.proof_substS_ofRen]
  | fork P Q c r ih ih' =>
    simp only [CTm.subst, CTm.ren, MSubst.liftC_ofRen, ih, ih',
      MSubst.ofRen_all, FmlIn.proof_subst_ofRen]
  | join v r ih => simp only [CTm.subst, CTm.ren, ih, MSubst.ofRen_val, Tm.subst_ofRen]
  | detach v r ih => simp only [CTm.subst, CTm.ren, ih, MSubst.ofRen_val, Tm.subst_ofRen]
  | newlock R r ih =>
    simp only [CTm.subst, CTm.ren, MSubst.liftC_ofRen, ih,
      MSubst.ofRen_all, FmlIn.proof_subst_ofRen]
  | acquire v r ih => simp only [CTm.subst, CTm.ren, ih, MSubst.ofRen_val, Tm.subst_ofRen]
  | release v r ih => simp only [CTm.subst, CTm.ren, ih, MSubst.ofRen_val, Tm.subst_ofRen]
  | destroy v r ih => simp only [CTm.subst, CTm.ren, ih, MSubst.ofRen_val, Tm.subst_ofRen]

theorem proof_subst_subst {Γ Δ Θ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {χ : Comp Θ} {l : S.LTy}
    {P : S.CTy} (t : CTm T Γ ξ l P) (σ : MSubst ξ ζ) (τ : MSubst ζ χ) :
    (t.subst σ).subst τ = t.subst (σ.comp τ) := by
  induction t generalizing Δ Θ with
  | stoup => rfl
  | top => rfl
  | fst t ih => simp only [CTm.subst, ih]
  | snd t ih => simp only [CTm.subst, ih]
  | pair t s ih ih' => simp only [CTm.subst, ih, ih']
  | lam r ih => simp only [CTm.subst, MSubst.liftC_comp', ih]
  | fix s t ih ih' => simp only [CTm.subst, ih, ih']
  | app t v ih => simp only [CTm.subst, ih, MSubst.comp_val, Tm.subst_subst]
  | let_ v r ih => simp only [CTm.subst, MSubst.liftC_comp', ih, MSubst.comp_val, Tm.subst_subst]
  | op f v r ih => simp only [CTm.subst, MSubst.liftC_comp', ih, MSubst.comp_val, Tm.subst_subst]
  | letpair v r ih =>
    simp only [CTm.subst, MSubst.liftC_comp', ih, MSubst.comp_val, Tm.subst_subst]
  | case v r₁ r₂ ih ih' =>
    simp only [CTm.subst, MSubst.liftC_comp', ih, ih', MSubst.comp_val, Tm.subst_subst]
  | abort v => simp only [CTm.subst, MSubst.comp_val, Tm.subst_subst]
  | slet t u ih ih' => simp only [CTm.subst, ih, ih']
  | observe A P r ih =>
    simp only [CTm.subst, MSubst.liftG_comp', ih, MSubst.comp_all, Subst.lift_comp,
      Assn.proof_substS_substS]
  | fork P Q c r ih ih' =>
    simp only [CTm.subst, MSubst.liftC_comp', ih, ih', MSubst.comp_all, FmlIn.proof_subst_subst]
  | join v r ih => simp only [CTm.subst, ih, MSubst.comp_val, Tm.subst_subst]
  | detach v r ih => simp only [CTm.subst, ih, MSubst.comp_val, Tm.subst_subst]
  | newlock R r ih =>
    simp only [CTm.subst, MSubst.liftC_comp', ih, MSubst.comp_all, FmlIn.proof_subst_subst]
  | acquire v r ih => simp only [CTm.subst, ih, MSubst.comp_val, Tm.subst_subst]
  | release v r ih => simp only [CTm.subst, ih, MSubst.comp_val, Tm.subst_subst]
  | destroy v r ih => simp only [CTm.subst, ih, MSubst.comp_val, Tm.subst_subst]

end CTm

end Ref

end SSA.Designated
