module

public import Silmaril.SSA.Krishnaswami9BA.Conc.Marks.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.Marks.Part1

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Marks.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

noncomputable section

namespace SSA

variable {S : Sig}

theorem Subst.pair_comp_lift {Γ Δ : Ctx S} {A B : S.Ty} (σ : Subst Γ Δ) :
    (Subst.pair (A := A) (B := B)).comp σ.lift.lift = σ.lift.comp Subst.pair :=
  Subst.proof_pair_comp_lift σ

namespace MSubst

variable {Γ Δ Θ : Ctx S} {c : Comp Γ} {d : Comp Δ} {e : Comp Θ} {A B : S.Ty}

theorem id_comp (σ : MSubst c d) : (id c).comp σ = σ :=
  ext' (Subst.id_comp _) (Subst.id_comp _)

theorem comp_id (σ : MSubst c d) : σ.comp (id d) = σ :=
  ext' (Subst.comp_id _) (Subst.comp_id _)

theorem consC_comp (σ : MSubst c d) (v : Tm S .pure d.ctx A) (τ : MSubst d e) :
    (σ.consC v).comp τ = (σ.comp τ).consC (v.subst τ.val) :=
  ext' ((Subst.cons_comp _ _ _).trans (congrArg _ (Tm.lg_subst v τ).symm)) (Subst.cons_comp _ _ _)

theorem consG_comp (σ : MSubst c d) (t : Tm S .pure Δ A) (τ : MSubst d e) :
    (σ.consG t).comp τ = (σ.comp τ).consG (t.subst τ.all) :=
  ext' (Subst.cons_comp _ _ _) rfl

theorem liftC_comp_consC (σ : MSubst c d) (τ : MSubst d e) (v : Tm S .pure e.ctx A) :
    σ.liftC.comp (τ.consC v) = (σ.comp τ).consC v :=
  ext' (Subst.lift_comp_cons _ _ _) (Subst.lift_comp_cons _ _ _)

theorem liftG_comp_consG (σ : MSubst c d) (τ : MSubst d e) (t : Tm S .pure Θ A) :
    σ.liftG.comp (τ.consG t) = (σ.comp τ).consG t :=
  ext' (Subst.lift_comp_cons _ _ _) rfl

theorem wkC_eq_ofRen : (wkC9BA (c := c) (A := A)) = ofRen MRen.wkC :=
  ext' Subst.wk_eq_ofRen Subst.wk_eq_ofRen

theorem wkG_eq_ofRen : (wkG9BA (c := c) (A := A)) = ofRen MRen.wkG := ext' Subst.wk_eq_ofRen rfl

theorem wkC_comp_liftC (σ : MSubst c d) : (wkC9BA (A := A)).comp σ.liftC = σ.comp wkC9BA :=
  ext' (Subst.wk_comp_lift _) (Subst.wk_comp_lift _)

theorem wkG_comp_liftG (σ : MSubst c d) : (wkG9BA (A := A)).comp σ.liftG = σ.comp wkG9BA :=
  ext' (Subst.wk_comp_lift _) ((Subst.id_comp _).trans (Subst.comp_id _).symm)

theorem Subst.wk_comp_cons' {Γ Δ : Ctx S} {A : S.Ty} (σ : Subst Γ Δ) (v : Tm S .pure Δ A) :
    (Subst.wk (A := A)).comp (σ.cons v) = σ := by
  funext B x
  show ((σ x : Tm S .pure Δ B)).up = σ x
  rw [Tm.up_pure]

/-- A value for a computational variable, after the weakening by it. -/
theorem wkC_comp_consC (σ : MSubst c d) (v : Tm S .pure d.ctx A) :
    (wkC9BA (A := A)).comp (σ.consC v) = σ :=
  ext' (Subst.wk_comp_cons' _ _) (Subst.wk_comp_cons' _ _)

/-- A logical term for a ghost variable, after the weakening by it. -/
theorem wkG_comp_consG (σ : MSubst c d) (t : Tm S .pure Δ A) :
    (wkG9BA (A := A)).comp (σ.consG t) = σ :=
  ext' (Subst.wk_comp_cons' _ _) (Subst.id_comp _)

theorem pair_comp_liftC (σ : MSubst c d) :
    (pair (A := A) (B := B)).comp σ.liftC.liftC = σ.liftC.comp pair :=
  ext' (Subst.pair_comp_lift _) (Subst.pair_comp_lift _)

end MSubst

namespace Comp

theorem allIn_incl : (Γ : Ctx S) → ∀ ⦃A : S.Ty⦄ (x : Var (all9BA Γ).ctx A),
    allIn Γ ((all9BA Γ).incl x) = x
  | _ :: _, _, .z => rfl
  | _ :: Γ, _, .s x => congrArg Var.s (allIn_incl Γ x)

end Comp

/-- It is the term, as a logical term. -/
theorem Tm.lg_ofAll {ε : Eff} {Γ : Ctx S} {A : S.Ty} (v : Tm S ε Γ A) : (Tm.ofAll v).lg = v :=
  Tm.proof_lg_ofAll v

/-- A substitution, at the markings with every variable computational. -/
def MSubst.ofAll {Γ Δ : Ctx S} (σ : Subst Γ Δ) : MSubst (Comp.all9BA Γ) (Comp.all9BA Δ) :=
  ⟨σ, fun _ x => Tm.ofAll (σ ((Comp.all9BA Γ).incl x)), fun _ _ => Tm.lg_ofAll _⟩

section OfAll

variable {Γ Δ : Ctx S} {A B : S.Ty} {ε : Eff}

@[simp] theorem MRen.ofAll_all (ρ : Ren Γ Δ) : (MRen.ofAll ρ).all = ρ :=
  MRen.proof_ofAll_all ρ

@[simp] theorem MSubst.ofAll_all (σ : Subst Γ Δ) : (MSubst.ofAll σ).all = σ := rfl

theorem Tm.ofAll_ren (v : Tm S ε Γ A) (ρ : Ren Γ Δ) :
    Tm.ofAll (v.ren ρ) = (Tm.ofAll v).ren (MRen.ofAll ρ).val :=
  Tm.proof_ofAll_ren v ρ

theorem MRen.ofAll_lift (ρ : Ren Γ Δ) :
    (MRen.ofAll ρ).liftC (A := A) = MRen.ofAll ρ.lift :=
  MRen.proof_ofAll_lift ρ

theorem MSubst.ofAll_id : MSubst.ofAll (Subst.id Γ) = MSubst.id (Comp.all9BA Γ) :=
  MSubst.ext' rfl (by
    funext B x
    exact congrArg Tm.var (Comp.allIn_incl Γ x))

theorem MSubst.ofAll_wk :
    MSubst.ofAll (Subst.wk (Γ := Γ) (A := A)) = MSubst.wkC9BA (c := Comp.all9BA Γ) :=
  MSubst.ext' rfl (by
    funext B x
    exact congrArg (fun y => Tm.var (Var.s y)) (Comp.allIn_incl Γ x))

theorem MSubst.ofAll_ofRen (ρ : Ren Γ Δ) :
    MSubst.ofAll (Subst.ofRen ρ) = MSubst.ofRen (MRen.ofAll ρ) := rfl

theorem MRen.ofAll_wk : MRen.ofAll (Ren.wk (Γ := Γ) (A := A)) = MRen.wkC (c := Comp.all9BA Γ) :=
  MRen.ext' rfl (by
    funext B x
    exact congrArg Var.s (Comp.allIn_incl Γ x))

end OfAll

/-! ## Environments -/

namespace Ref

open Nom

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type} [NomSepAlg 𝔸 W]

namespace ModelD16

variable (I : ModelD16 𝔸 S W) {Γ Δ : Ctx S} {A : S.Ty}

/-- The newest variable, computational, at an environment. -/
theorem val_lg_z (c : Comp Γ) (γ : I.env Γ) (a : I.ty A) :
    I.val (Tm.lg (c := c.c (A := A)) (.var .z)) ((γ, a) : I.env (A :: Γ)) = a := by
  simp only [Tm.lg, Tm.ren, ModelD16.val]
  rfl

/-- A value under one more computational variable, at an environment. -/
theorem val_lg_wk {B : S.Ty} {c : Comp Γ} (v : Tm S .pure c.ctx A) (γ : I.env Γ) (b : I.ty B) :
    I.val (Tm.lg (c := c.c (A := B)) v.wk) ((γ, b) : I.env (B :: Γ)) = I.val v.lg γ := by
  rw [Tm.lg_wkC, I.val_ren, I.renEnv_wk]

/-- A value under one more ghost variable, at an environment. -/
theorem val_lg_wkG {B : S.Ty} {c : Comp Γ} (v : Tm S .pure c.ctx A) (γ : I.env Γ) (b : I.ty B) :
    I.val (Tm.lg (c := c.g (A := B)) v) ((γ, b) : I.env (B :: Γ)) = I.val v.lg γ := by
  rw [Tm.lg_wkG, I.val_ren, I.renEnv_wk]

end ModelD16

end Ref

end SSA
