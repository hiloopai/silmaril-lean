module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.Marks.Thms
public import Silmaril.SSA.Krishnaswami9BA.Iter.Syntax.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Marks.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

noncomputable section

namespace SSA

variable {S : Sig}

namespace Comp

/-- The marking with every variable computational.  By the recursor, so that `all (A :: Γ)` is
`(all Γ).c` for the unifier. -/
@[reducible] def all9BA (Γ : Ctx S) : Comp Γ :=
  List.rec (motive := fun Γ => Comp Γ) .nil (fun _ _ m => m.c) Γ

variable {Γ : Ctx S} {A : S.Ty}

/-- The newest variable, computational, is itself among all the variables. -/
theorem incl_c_z (c : Comp Γ) : (c.c (A := A)).incl .z = .z := rfl

theorem incl_c_s {B : S.Ty} (c : Comp Γ) (x : Var c.ctx B) :
    (c.c (A := A)).incl (.s x) = .s (c.incl x) := rfl

theorem incl_g_s {B : S.Ty} (c : Comp Γ) (x : Var c.ctx B) :
    (c.g (A := A)).incl x = .s (c.incl x) := rfl

theorem ctx_all9BA : (Γ : Ctx S) → (all9BA Γ).ctx = Γ
  | [] => rfl
  | A :: Γ => congrArg (A :: ·) (ctx_all9BA Γ)

end Comp

namespace MRen

variable {Γ Δ Θ : Ctx S} {c : Comp Γ} {d : Comp Δ} {e : Comp Θ} {A B : S.Ty}

/-- The exchange of the two newest variables, both computational. -/
abbrev swap9BA : MRen ((c.c (A := A)).c (A := B)) ((c.c (A := B)).c (A := A)) :=
  ⟨Ren.swap, Ren.swap, fun _ x => by
      match x with
      | .z => rfl
      | .s .z => rfl
      | .s (.s x) => rfl⟩

end MRen

namespace Tm

variable {Γ Δ : Ctx S} {c : Comp Γ} {d : Comp Δ} {A B : S.Ty} {ε : Eff}

theorem lg_pair {B : S.Ty} (v : Tm S ε c.ctx A) (w : Tm S ε c.ctx B) :
    (Tm.pair v w).lg = .pair v.lg w.lg := rfl

end Tm

namespace MSubst

variable {Γ Δ Θ : Ctx S} {c : Comp Γ} {d : Comp Δ} {e : Comp Θ} {A B : S.Ty}

/-- Weakening by a computational variable. -/
abbrev wkC9BA : MSubst c (c.c (A := A)) := ⟨Subst.wk, Subst.wk, fun _ _ => rfl⟩

/-- Weakening by a ghost variable. -/
def wkG9BA : MSubst c (c.g (A := A)) := ⟨Subst.wk, Subst.id c.ctx, fun _ _ => rfl⟩

/-- `[(x, y)/w]`: the newest variable, of a product type and computational, is the pair of two
new computational variables. -/
abbrev pair {B : S.Ty} : MSubst (c.c (A := .prod A B)) ((c.c (A := A)).c (A := B)) :=
  ⟨Subst.pair, Subst.pair, fun _ x => by
    cases x with
    | z => rfl
    | s x => rfl⟩

@[simp] theorem wkC_all : (wkC9BA (c := c) (A := A)).all = Subst.wk := rfl

@[simp] theorem wkC_val : (wkC9BA (c := c) (A := A)).val = Subst.wk := rfl

@[simp] theorem wkG_all : (wkG9BA (c := c) (A := A)).all = Subst.wk := rfl

@[simp] theorem wkG_val : (wkG9BA (c := c) (A := A)).val = Subst.id c.ctx := rfl

end MSubst

/-! ## The laws of substitutions of marked contexts -/

theorem Subst.wk_comp_lift {Γ Δ : Ctx S} {A : S.Ty} (σ : Subst Γ Δ) :
    (Subst.wk (A := A)).comp σ.lift = σ.comp Subst.wk := by
  funext B x
  show ((σ x).wk : Tm S .pure (A :: Δ) B).up = (σ x).subst Subst.wk
  rw [Tm.up_pure, Tm.subst_wk_eq]

/-! ## The marking with every variable computational -/

namespace Comp

/-- A variable, as a computational variable of `all Γ`. -/
def allIn : (Γ : Ctx S) → Ren Γ (all9BA Γ).ctx
  | [] => Ren.id []
  | _ :: Γ => (allIn Γ).lift

theorem incl_allIn : (Γ : Ctx S) → ∀ ⦃A : S.Ty⦄ (x : Var Γ A), (all9BA Γ).incl (allIn Γ x) = x
  | _ :: _, _, .z => rfl
  | _ :: Γ, _, .s x => congrArg Var.s (incl_allIn Γ x)

end Comp

/-- A term, as one over the computational variables of `Comp.all Γ`. -/
abbrev Tm.ofAll {ε : Eff} {Γ : Ctx S} {A : S.Ty} (v : Tm S ε Γ A) : Tm S ε (Comp.all9BA Γ).ctx A :=
  v.ren (Comp.allIn Γ)

/-- A renaming, at the markings with every variable computational. -/
def MRen.ofAll {Γ Δ : Ctx S} (ρ : Ren Γ Δ) : MRen (Comp.all9BA Γ) (Comp.all9BA Δ) :=
  ⟨ρ, fun _ x => Comp.allIn Δ (ρ ((Comp.all9BA Γ).incl x)), fun _ _ => Comp.incl_allIn Δ _⟩

end SSA
