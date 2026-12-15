module

public import Silmaril.SSA.Krishnaswami.EEC.Eqv.Thms
public import Silmaril.SSA.Krishnaswami.EEC.SemSubst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/EEC/Sound.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# EEC†: soundness in Elgot models (proofs.md §8.7)

If `t = t'` is derivable, then `⟦t⟧ = ⟦t'⟧` in every Elgot model, provided the model validates the
side condition of the two uniformity rules: every map `h` they are used with has a pure Kleisli
form.

The iteration rules are the four laws of `it` (`SSA/Cat/Elgot.lean`), which are the laws
(E1)–(E4) of `K_d` read through Kleisli forms.  The fix rules are the same four laws in the dual
model.
-/

@[expose] public section

universe v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

attribute [local simp] comp_lift_assoc comp_toUnit comp_toUnit_assoc


namespace EEC

namespace Interp

variable {S : Sig} {M : ElgotModel V} (I : Interp S M)

/-! ## The laws of `it` and `fx` -/

theorem it_fix (S₁ S₂ : RTy S.Base) {Γ : V}
    (t : Γ ⟶ M.hom (I.ct S₁.toC) (M.coprod (I.ct S₂.toC) (I.ct S₁.toC))) :
    I.it S₁ S₂ t = M.comp t (M.copair (toUnit Γ ≫ M.id _) (I.it S₁ S₂ t)) :=
  Model.it_fix M.itD (I.ret S₁) (I.ret S₂) t

theorem it_nat (S₁ S₂ S₂' : RTy S.Base) {Γ : V}
    (t : Γ ⟶ M.hom (I.ct S₁.toC) (M.coprod (I.ct S₂.toC) (I.ct S₁.toC)))
    (u : Γ ⟶ M.hom (I.ct S₂.toC) (I.ct S₂'.toC)) :
    M.comp (I.it S₁ S₂ t) u =
      I.it S₁ S₂' (M.comp t (M.copair (M.comp u (toUnit Γ ≫ M.cinl _ _))
        (toUnit Γ ≫ M.cinr _ _))) :=
  Model.it_nat M.itD (I.ret S₁) (I.ret S₂) (I.ret S₂') t u

theorem it_codiag (S₁ S₂ : RTy S.Base) {Γ : V}
    (t : Γ ⟶ M.hom (I.ct S₁.toC)
      (M.coprod (M.coprod (I.ct S₂.toC) (I.ct S₁.toC)) (I.ct S₁.toC))) :
    I.it S₁ S₂ (I.it S₁ (.oplus S₂ S₁) t) =
      I.it S₁ S₂ (M.comp t (M.copair (toUnit Γ ≫ M.id _) (toUnit Γ ≫ M.cinr _ _))) :=
  Model.it_codiag M.itD (I.ret S₁) (I.ret S₂) t

theorem it_unif (S₁ S₁' S₂ : RTy S.Base) {Γ : V}
    (h : Γ ⟶ M.hom (I.ct S₁.toC) (I.ct S₁'.toC)) (w : Γ ⊗ I.vt S₁.car ⟶ I.vt S₁'.car)
    (hw : Model.toK (I.ret S₁) (I.ret S₁') h = M.Kd.pure w)
    (t : Γ ⟶ M.hom (I.ct S₁.toC) (M.coprod (I.ct S₂.toC) (I.ct S₁.toC)))
    (t' : Γ ⟶ M.hom (I.ct S₁'.toC) (M.coprod (I.ct S₂.toC) (I.ct S₁'.toC)))
    (hyp : M.comp t (M.copair (toUnit Γ ≫ M.cinl _ _) (M.comp h (toUnit Γ ≫ M.cinr _ _))) =
      M.comp h t') :
    I.it S₁ S₂ t = M.comp h (I.it S₁' S₂ t') :=
  Model.it_unif M.itD (I.ret S₁) (I.ret S₁') (I.ret S₂) h w hw t t' hyp

theorem fx_fix (L L' : LTy S.Base) {Γ : V}
    (t : Γ ⟶ M.hom (M.prod (I.ct L.toC) (I.ct L'.toC)) (I.ct L'.toC)) :
    I.fx L L' t = M.comp (M.pair (toUnit Γ ≫ M.id _) (I.fx L L' t)) t :=
  Model.it_fix (M := M.toModel.dual) M.itL (I.lab L') (I.lab L) t

theorem fx_nat (L₀ L L' : LTy S.Base) {Γ : V}
    (t : Γ ⟶ M.hom (M.prod (I.ct L.toC) (I.ct L'.toC)) (I.ct L'.toC))
    (u : Γ ⟶ M.hom (I.ct L₀.toC) (I.ct L.toC)) :
    M.comp u (I.fx L L' t) =
      I.fx L₀ L' (M.comp (M.pair (M.comp (toUnit Γ ≫ M.pfst _ _) u) (toUnit Γ ≫ M.psnd _ _)) t) :=
  Model.it_nat (M := M.toModel.dual) M.itL (I.lab L') (I.lab L) (I.lab L₀) t u

theorem fx_diag (L L' : LTy S.Base) {Γ : V}
    (t : Γ ⟶ M.hom (M.prod (M.prod (I.ct L.toC) (I.ct L'.toC)) (I.ct L'.toC)) (I.ct L'.toC)) :
    I.fx L L' (I.fx (.with_ L L') L' t) =
      I.fx L L' (M.comp (M.pair (toUnit Γ ≫ M.id _) (toUnit Γ ≫ M.psnd _ _)) t) :=
  Model.it_codiag (M := M.toModel.dual) M.itL (I.lab L') (I.lab L) t

theorem fx_unif (L L₁ L₁' : LTy S.Base) {Γ : V}
    (h : Γ ⟶ M.hom (I.ct L₁'.toC) (I.ct L₁.toC)) (w : Γ ⊗ I.vt L₁.car ⟶ I.vt L₁'.car)
    (hw : Model.toK (M := M.toModel.dual) (I.lab L₁) (I.lab L₁') h = M.Kl.pure w)
    (t : Γ ⟶ M.hom (M.prod (I.ct L.toC) (I.ct L₁.toC)) (I.ct L₁.toC))
    (t' : Γ ⟶ M.hom (M.prod (I.ct L.toC) (I.ct L₁'.toC)) (I.ct L₁'.toC))
    (hyp : M.comp (M.pair (toUnit Γ ≫ M.pfst _ _) (M.comp (toUnit Γ ≫ M.psnd _ _) h)) t =
      M.comp t' h) :
    I.fx L L₁ t = M.comp (I.fx L L₁' t') h :=
  Model.it_unif (M := M.toModel.dual) M.itL (I.lab L₁) (I.lab L₁') (I.lab L) h w hw t t' hyp

/-! ## Soundness -/

/-- The model validates a side condition for the uniformity rules when every map `h` it admits
is *pure in the model*: its Kleisli form is `⌈w⌉` for a map `w` of `V` (proofs.md §8.7). -/
structure Validates (U : Side S) : Prop where
  ret : ∀ {Γ : Ctx S} {S₁ S₁' : RTy S.Base} (h : Cmp S Γ (some S₁.toC) S₁'.toC), U.ret h →
    ∃ w, Model.toK (I.ret S₁) (I.ret S₁') (I.interpC h) = M.Kd.pure w
  lab : ∀ {Γ : Ctx S} {L' L : LTy S.Base} (h : Cmp S Γ (some L'.toC) L.toC), U.lab h →
    ∃ w, Model.toK (M := M.toModel.dual) (I.lab L) (I.lab L') (I.interpC h) = M.Kl.pure w

end Interp

end EEC

end SSA
