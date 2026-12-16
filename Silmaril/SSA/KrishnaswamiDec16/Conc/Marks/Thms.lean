module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.Marks.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.Marks

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Marks.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

variable {S : Sig}

namespace MRen

variable {Γ Δ Θ : Ctx S} {c : Comp Γ} {d : Comp Δ} {e : Comp Θ} {A B : S.Ty}

theorem ext' {ρ ρ' : MRen c d} (h : ρ.all = ρ'.all) (h' : ρ.val = ρ'.val) : ρ = ρ' :=
  proof_ext' h h'

@[simp] theorem id_all (c : Comp Γ) : (id c).all = Ren.id Γ :=
  proof_id_all c

@[simp] theorem id_val (c : Comp Γ) : (id c).val = Ren.id c.ctx :=
  proof_id_val c

@[simp] theorem liftC_all (ρ : MRen c d) : (ρ.liftC (A := A)).all = ρ.all.lift :=
  proof_liftC_all ρ

@[simp] theorem liftC_val (ρ : MRen c d) : (ρ.liftC (A := A)).val = ρ.val.lift :=
  proof_liftC_val ρ

@[simp] theorem liftG_all (ρ : MRen c d) : (ρ.liftG (A := A)).all = ρ.all.lift :=
  proof_liftG_all ρ

@[simp] theorem liftG_val (ρ : MRen c d) : (ρ.liftG (A := A)).val = ρ.val :=
  proof_liftG_val ρ

@[simp] theorem wkC_all : (wkC (c := c) (A := A)).all = Ren.wk :=
  proof_wkC_all

@[simp] theorem wkC_val : (wkC (c := c) (A := A)).val = Ren.wk :=
  proof_wkC_val

@[simp] theorem wkG_all : (wkG (c := c) (A := A)).all = Ren.wk :=
  proof_wkG_all

theorem liftC_id : (id c).liftC (A := A) = id c.c := ext' Ren.lift_id Ren.lift_id

theorem liftG_id : (id c).liftG (A := A) = id c.g := ext' Ren.lift_id rfl

theorem liftC_comp' (ρ : MRen c d) (ρ' : MRen d e) :
    (ρ.comp ρ').liftC (A := A) = ρ.liftC.comp ρ'.liftC :=
  ext' (Ren.lift_comp ρ.all ρ'.all) (Ren.lift_comp ρ.val ρ'.val)

theorem liftG_comp' (ρ : MRen c d) (ρ' : MRen d e) :
    (ρ.comp ρ').liftG (A := A) = ρ.liftG.comp ρ'.liftG :=
  ext' (Ren.lift_comp ρ.all ρ'.all) rfl

end MRen

namespace Tm

variable {Γ Δ : Ctx S} {c : Comp Γ} {d : Comp Δ} {A B : S.Ty} {ε : Eff}

theorem lg_var_z :
    (Tm.var (ε := ε) (.z : Var (A :: c.ctx) A)).lg (c := c.c (A := A)) = .var .z := rfl

theorem lg_var (x : Var c.ctx A) : (Tm.var (ε := ε) x).lg = .var (c.incl x) := rfl

end Tm

namespace MSubst

variable {Γ Δ Θ : Ctx S} {c : Comp Γ} {d : Comp Δ} {e : Comp Θ} {A B : S.Ty}

theorem ext' {σ σ' : MSubst c d} (h : σ.all = σ'.all) (h' : σ.val = σ'.val) : σ = σ' :=
  proof_ext' h h'

@[simp] theorem id_all (c : Comp Γ) : (id c).all = Subst.id Γ :=
  proof_id_all c

@[simp] theorem id_val (c : Comp Γ) : (id c).val = Subst.id c.ctx :=
  proof_id_val c

@[simp] theorem ofRen_all (ρ : MRen c d) : (ofRen ρ).all = Subst.ofRen ρ.all :=
  proof_ofRen_all ρ

@[simp] theorem ofRen_val (ρ : MRen c d) : (ofRen ρ).val = Subst.ofRen ρ.val :=
  proof_ofRen_val ρ

@[simp] theorem liftC_all (σ : MSubst c d) : (σ.liftC (A := A)).all = σ.all.lift :=
  proof_liftC_all σ

@[simp] theorem liftC_val (σ : MSubst c d) : (σ.liftC (A := A)).val = σ.val.lift :=
  proof_liftC_val σ

@[simp] theorem liftG_all (σ : MSubst c d) : (σ.liftG (A := A)).all = σ.all.lift :=
  proof_liftG_all σ

@[simp] theorem liftG_val (σ : MSubst c d) : (σ.liftG (A := A)).val = σ.val :=
  proof_liftG_val σ

@[simp] theorem consC_all (σ : MSubst c d) (v : Tm S .pure d.ctx A) :
    (σ.consC v).all = σ.all.cons v.lg :=
  proof_consC_all σ v

@[simp] theorem consC_val (σ : MSubst c d) (v : Tm S .pure d.ctx A) :
    (σ.consC v).val = σ.val.cons v :=
  proof_consC_val σ v

@[simp] theorem consG_all (σ : MSubst c d) (t : Tm S .pure Δ A) :
    (σ.consG t).all = σ.all.cons t :=
  proof_consG_all σ t

@[simp] theorem consG_val (σ : MSubst c d) (t : Tm S .pure Δ A) :
    (σ.consG t).val = σ.val :=
  proof_consG_val σ t

theorem liftC_id : (id c).liftC (A := A) = id c.c := ext' Subst.lift_id Subst.lift_id

theorem liftG_id : (id c).liftG (A := A) = id c.g := ext' Subst.lift_id rfl

theorem liftC_ofRen (ρ : MRen c d) : (ofRen ρ).liftC (A := A) = ofRen ρ.liftC :=
  ext' (Subst.lift_ofRen _) (Subst.lift_ofRen _)

theorem liftG_ofRen (ρ : MRen c d) : (ofRen ρ).liftG (A := A) = ofRen ρ.liftG :=
  ext' (Subst.lift_ofRen _) rfl

end MSubst

namespace MSubst

variable {Γ Δ Θ : Ctx S} {c : Comp Γ} {d : Comp Δ} {e : Comp Θ} {A : S.Ty}

@[simp] theorem comp_all (σ : MSubst c d) (τ : MSubst d e) :
    (σ.comp τ).all = σ.all.comp τ.all :=
  proof_comp_all σ τ

@[simp] theorem comp_val (σ : MSubst c d) (τ : MSubst d e) :
    (σ.comp τ).val = σ.val.comp τ.val :=
  proof_comp_val σ τ

theorem liftC_comp' (σ : MSubst c d) (τ : MSubst d e) :
    (σ.comp τ).liftC (A := A) = σ.liftC.comp τ.liftC :=
  ext' (Subst.lift_comp σ.all τ.all) (Subst.lift_comp σ.val τ.val)

theorem liftG_comp' (σ : MSubst c d) (τ : MSubst d e) :
    (σ.comp τ).liftG (A := A) = σ.liftG.comp τ.liftG :=
  ext' (Subst.lift_comp σ.all τ.all) rfl

end MSubst

namespace Ref

open Nom

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type} [NomSepAlg 𝔸 W]

namespace ModelD16

variable (I : ModelD16 𝔸 S W) {Γ Δ : Ctx S} {A : S.Ty}

/-- **The value of `v.lg`** is the value of `v` at the computational part of the environment. -/
theorem val_lg {c : Comp Γ} (v : Tm S .pure c.ctx A) (γ : I.env Γ) :
    I.val v.lg γ = I.val v (I.cenv c γ) :=
  I.val_ren v c.incl γ

theorem var_cenv (c : Comp Γ) (γ : I.env Γ) (x : Var c.ctx A) :
    I.var x (I.cenv c γ) = I.var (c.incl x) γ :=
  I.var_renEnv c.incl γ x

theorem cenv_smul (c : Comp Γ) (π : FinPerm 𝔸) (γ : I.env Γ) :
    I.cenv c (π • γ) = π • I.cenv c γ :=
  I.renEnv_smul c.incl π γ

/-- A computational variable is in the computational part. -/
theorem cenv_c (c : Comp Γ) (γ : I.env Γ) (a : I.ty A) :
    I.cenv (c.c (A := A)) ((γ, a) : I.env (A :: Γ)) = (I.cenv c γ, a) :=
  I.renEnv_lift c.incl γ a

/-- A ghost variable is not. -/
theorem cenv_g (c : Comp Γ) (γ : I.env Γ) (a : I.ty A) :
    I.cenv (c.g (A := A)) ((γ, a) : I.env (A :: Γ)) = I.cenv c γ :=
  proof_cenv_g I c γ a

/-- The computational part of a renamed environment. -/
theorem cenv_renEnv {c : Comp Γ} {d : Comp Δ} (ρ : MRen c d) (δ : I.env Δ) :
    I.cenv c (I.renEnv ρ.all δ) = I.renEnv ρ.val (I.cenv d δ) :=
  I.env_ext fun B x => by
    rw [var_cenv, var_renEnv, var_renEnv, var_cenv, ρ.sq]

/-- The computational part of a substituted environment. -/
theorem cenv_substEnv {c : Comp Γ} {d : Comp Δ} (σ : MSubst c d) (δ : I.env Δ) :
    I.cenv c (I.substEnv σ.all δ) = I.substEnv σ.val (I.cenv d δ) :=
  I.env_ext fun B x => by
    rw [var_cenv, var_substEnv, var_substEnv, ← σ.sq, val_lg]

end ModelD16

end Ref

end SSA
