module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.Marks.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Marks.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

variable {S : Sig}

namespace MRen

variable {Γ Δ Θ : Ctx S} {c : Comp Γ} {d : Comp Δ} {e : Comp Θ} {A B : S.Ty}

theorem proof_ext' {ρ ρ' : MRen c d} (h : ρ.all = ρ'.all) (h' : ρ.val = ρ'.val) : ρ = ρ' := by
  cases ρ
  cases ρ'
  cases h
  cases h'
  rfl

@[local simp] theorem proof_id_all (c : Comp Γ) : (id c).all = Ren.id Γ := rfl

@[local simp] theorem proof_id_val (c : Comp Γ) : (id c).val = Ren.id c.ctx := rfl

@[local simp] theorem proof_liftC_all (ρ : MRen c d) : (ρ.liftC (A := A)).all = ρ.all.lift := rfl

@[local simp] theorem proof_liftC_val (ρ : MRen c d) : (ρ.liftC (A := A)).val = ρ.val.lift := rfl

@[local simp] theorem proof_liftG_all (ρ : MRen c d) : (ρ.liftG (A := A)).all = ρ.all.lift := rfl

@[local simp] theorem proof_liftG_val (ρ : MRen c d) : (ρ.liftG (A := A)).val = ρ.val := rfl

@[local simp] theorem proof_wkC_all : (wkC (c := c) (A := A)).all = Ren.wk := rfl

@[local simp] theorem proof_wkC_val : (wkC (c := c) (A := A)).val = Ren.wk := rfl

@[local simp] theorem proof_wkG_all : (wkG (c := c) (A := A)).all = Ren.wk := rfl

end MRen

namespace MSubst

variable {Γ Δ Θ : Ctx S} {c : Comp Γ} {d : Comp Δ} {e : Comp Θ} {A B : S.Ty}

theorem proof_ext' {σ σ' : MSubst c d} (h : σ.all = σ'.all) (h' : σ.val = σ'.val) : σ = σ' := by
  cases σ
  cases σ'
  cases h
  cases h'
  rfl

@[local simp] theorem proof_id_all (c : Comp Γ) : (id c).all = Subst.id Γ := rfl

@[local simp] theorem proof_id_val (c : Comp Γ) : (id c).val = Subst.id c.ctx := rfl

@[local simp] theorem proof_ofRen_all (ρ : MRen c d) : (ofRen ρ).all = Subst.ofRen ρ.all := rfl

@[local simp] theorem proof_ofRen_val (ρ : MRen c d) : (ofRen ρ).val = Subst.ofRen ρ.val := rfl

@[local simp] theorem proof_liftC_all (σ : MSubst c d) : (σ.liftC (A := A)).all = σ.all.lift := rfl

@[local simp] theorem proof_liftC_val (σ : MSubst c d) : (σ.liftC (A := A)).val = σ.val.lift := rfl

@[local simp] theorem proof_liftG_all (σ : MSubst c d) : (σ.liftG (A := A)).all = σ.all.lift := rfl

@[local simp] theorem proof_liftG_val (σ : MSubst c d) : (σ.liftG (A := A)).val = σ.val := rfl

@[local simp] theorem proof_consC_all (σ : MSubst c d) (v : Tm S .pure d.ctx A) :
    (σ.consC v).all = σ.all.cons v.lg := rfl

@[local simp] theorem proof_consC_val (σ : MSubst c d) (v : Tm S .pure d.ctx A) :
    (σ.consC v).val = σ.val.cons v := rfl

@[local simp] theorem proof_consG_all (σ : MSubst c d) (t : Tm S .pure Δ A) :
    (σ.consG t).all = σ.all.cons t := rfl

@[local simp] theorem proof_consG_val (σ : MSubst c d) (t : Tm S .pure Δ A) :
    (σ.consG t).val = σ.val := rfl

end MSubst

namespace MSubst

variable {Γ Δ Θ : Ctx S} {c : Comp Γ} {d : Comp Δ} {e : Comp Θ} {A : S.Ty}

@[local simp] theorem proof_comp_all (σ : MSubst c d) (τ : MSubst d e) :
    (σ.comp τ).all = σ.all.comp τ.all := rfl

@[local simp] theorem proof_comp_val (σ : MSubst c d) (τ : MSubst d e) :
    (σ.comp τ).val = σ.val.comp τ.val := rfl

end MSubst

namespace Ref

open Nom

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type} [NomSepAlg 𝔸 W]

namespace ModelD16

variable (I : ModelD16 𝔸 S W) {Γ Δ : Ctx S} {A : S.Ty}

theorem proof_cenv_g (c : Comp Γ) (γ : I.env Γ) (a : I.ty A) :
    I.cenv (c.g (A := A)) ((γ, a) : I.env (A :: Γ)) = I.cenv c γ :=
  I.env_ext fun B x => by
    show I.var x (I.renEnv (c.incl.comp Ren.wk) ((γ, a) : I.env (A :: Γ))) =
      I.var x (I.renEnv c.incl γ)
    rw [var_renEnv, var_renEnv]
    rfl

end ModelD16

end Ref

end SSA
