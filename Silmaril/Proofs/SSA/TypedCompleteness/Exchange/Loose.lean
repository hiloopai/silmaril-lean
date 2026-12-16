module

public import Silmaril.SSA.TypedCompleteness.Exchange.Defs
public import Silmaril.Proofs.SSA.TypedCompleteness.Chains.Guard
public import Silmaril.SSA.Krishnaswami.Std.Assn.Thms

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Exchange.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}

abbrev X : sig.Ty := .base .loc
abbrev V (Γ : Ctx sig) := Tm sig .pure Γ (.base .val)
abbrev R (N : Type) [DecidableEq N] [Infinite N] (Γ : Ctx sig) (A : sig.Ty) :=
  RTm (model N) Γ (.arr A) .reg

abbrev Ty (r : R N Γ A) :=
  Der (specs N) (effects N) (.reg .part (.arr A .top .none) r .top Fx.none)

abbrev Eql (r s : R N Γ A) :=
  Der (specs N) (effects N) (.eqReg (.arr A .top .none) r s .top)

-- A permissive typing stable under the extra parameters of replacement.
abbrev Across (r : R N Γ A) :=
  ∀ {Δ : Ctx sig} (ρ : Ren Γ Δ), Ty (r.ren ρ)

variable {B : sig.Ty}

theorem across_ren {t : R N Γ A} (h : Across t) (ρ : Ren Γ Δ) : Across (t.ren ρ) := by
  intro Θ σ
  rw [Chains.Proofs.ren_comp]
  exact h _

theorem jump (a : Tm sig .pure Γ A) : Ty (N := N) (.app .stoup a) :=
  .conseq (.app .stoup a (Fx.le_none _)) (fun _ _ _ => trivial)

theorem allocTy (v : V Γ) {t : R N (X :: Γ) A} (h : Ty t) : Ty (.op .alloc v t) := by
  refine .subEffectReg (𝓔 := effects N) (ε := Fx.detNb.both Fx.none) ?_ (Fx.le_none _)
  refine .conseq (.op (𝓔 := effects N) (L := .arr A .top .none) (f := SEOp.alloc) (F := .top) (ε := Fx.none) v .unit
    (h.conseq (fun _ _ _ => trivial))) (fun _ w _ => ⟨emp, w, rfl, trivial, join_comm (join_emp w)⟩)

theorem newTy {t : R N (X :: Γ) A} (h : Ty t) : Ty (.new t) := by
  refine .subEffectReg (𝓔 := effects N) (ε := Fx.detNb.both Fx.none) ?_ (Fx.le_none _)
  exact .new (𝓔 := effects N) (L := .arr A .top .none) (ε := Fx.none) (h.conseq (fun _ _ _ => trivial))

theorem inhaleTy (P : Assn (model N) (B :: Γ)) {t : R N (B :: Γ) A} (h : Ty t) : Ty (.inhale B P t) := by
  refine .subEffectReg (𝓔 := effects N) (ε := Fx.none.both Fx.none) ?_ (Fx.le_none _)
  exact .inhale (𝓔 := effects N) (L := .arr A .top .none) (ε := Fx.none) (h.conseq (fun _ _ _ => trivial))

theorem emp_det (γ : (model N).env Γ) : ((Assn.emp (I := model N) (Γ := .unit :: Γ)).fam γ).Determinate :=
  fun _ _ _ _ _ _ _ hj hj' h h' => by
    obtain rfl := h
    obtain rfl := h'
    exact ⟨rfl, join_cancel hj hj'⟩

theorem exhaleTy {t : R N (.unit :: Γ) A} (h : Ty t) : Ty (.exhale .unit .emp t) := by
  refine .subEffectReg (𝓔 := effects N) (ε := Fx.detNb.both Fx.none) ?_ (Fx.le_none _)
  refine .conseq (.exhale (𝓔 := effects N) (L := .arr A .top .none) (F := .top) (ε := Fx.none)
    .unit emp_det (h.conseq (fun _ _ _ => trivial)))
    (fun _ w _ => ⟨emp, w, rfl, trivial, join_comm (join_emp w)⟩)

theorem lamTy {t : R N (B :: Γ) A} (h : Ty t) :
    Der (specs N) (effects N) (.lab .part (.arr A .top .none) (.lam t) (.arr B .top .none)) :=
  .lam (𝓔 := effects N) (ε := Fx.none) h

theorem appTy {t : R N (B :: Γ) A} (h : Ty t) (v : Tm sig .pure Γ B) : Ty (.app (.lam t) v) :=
  .app (lamTy h) v (Fx.le_none _)

theorem allocEq (v : V Γ) {t u : R N (X :: Γ) A} (h : Eql t u) :
    Eql (.op .alloc v t) (.op .alloc v u) :=
  .conseqEq (.congOp (𝓔 := effects N) (L := .arr A .top .none) (f := SEOp.alloc) (F := .top) .unit (fun _ => rfl)
    (h.conseqEq (fun _ _ _ => trivial))) (fun _ w _ => ⟨emp, w, rfl, trivial, join_comm (join_emp w)⟩)

theorem newEq {t u : R N (X :: Γ) A} (h : Eql t u) : Eql (.new t) (.new u) :=
  .congNew (h.conseqEq (fun _ _ _ => trivial))

theorem inhaleEq (P : Assn (model N) (B :: Γ)) {t u : R N (B :: Γ) A} (h : Eql t u) :
    Eql (.inhale B P t) (.inhale B P u) := .congInhale (h.conseqEq (fun _ _ _ => trivial))

end SSA.TypedCompleteness.Exchange.Proofs
