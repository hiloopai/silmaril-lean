module

public import Silmaril.SSA.IndexedKrishnaswami.Stoup
public import Silmaril.SSA.Krishnaswami.Lab.SemSubst.Thms
public import Silmaril.SSA.Krishnaswami.EEC.SemSubst.Thms
import Silmaril.Proofs.SSA.IndexedKrishnaswami.Stoup

/-! # Linear substitution commutes with expansion and denotes native composition -/

public section

namespace SSA.Indexed

open CategoryTheory

universe w v u
variable {S : Sig} {d : Dialect}
  {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

namespace Control

variable {Γ Ξ : Ctx S} {L M N : S.LTy} {P : S.CTy}

@[simp] theorem expand_ssubst (u : Control d S Γ M P) (t : Control d S Γ L (.lab M)) :
    (u.ssubst t).expand = u.expand.ssubst t.expand :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.expand_ssubst_control u t

theorem ssubst_stoup (u : Control d S Γ M P) : (u.ssubst .stoup).expand = u.expand := by
  rw [expand_ssubst, Control.expand, LTm.ssubst_stoup]

theorem ssubst_assoc (u : Control d S Γ N P) (t : Control d S Γ M (.lab N))
    (s : Control d S Γ L (.lab M)) :
    ((u.ssubst t).ssubst s).expand = (u.ssubst (t.ssubst s)).expand := by
  simp only [expand_ssubst, LTm.ssubst_ssubst]

theorem subst_ssubst (u : Control d S Γ M P) (t : Control d S Γ L (.lab M)) (σ : Subst Γ Ξ) :
    ((u.ssubst t).subst σ).expand = ((u.subst σ).ssubst (t.subst σ)).expand := by
  simp only [expand_subst, expand_ssubst, LTm.subst_ssubst]

theorem interp_ssubst {K : IndexedElgotFreyd.{w} V} (I : Interp S K)
    (u : Control d S Γ M P) (t : Control d S Γ L (.lab M)) :
    I.interpL (u.ssubst t).expand = I.sbind P (I.interpL u.expand) (I.interpL t.expand) := by
  rw [expand_ssubst, Interp.interpL_ssubst]

end Control

namespace Comp

open SSA.EEC (Cmp Stoup)

variable {Γ Ξ : SSA.EEC.Ctx S} {Δ : Stoup S} {P Q R : SSA.EEC.CTy S.Base}

@[simp] theorem expand_ssubst (u : Comp d S Γ (some P) Q) (t : Comp d S Γ Δ P) :
    (u.ssubst t).expand = u.expand.ssubst t.expand :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.expand_ssubst_comp u rfl t

theorem ssubst_stoup (u : Comp d S Γ (some P) Q) : (u.ssubst .stoup).expand = u.expand := by
  rw [expand_ssubst, Comp.expand, Cmp.ssubst_stoup]

theorem ssubst_assoc (u : Comp d S Γ (some Q) R) (t : Comp d S Γ (some P) Q)
    (s : Comp d S Γ Δ P) :
    ((u.ssubst t).ssubst s).expand = (u.ssubst (t.ssubst s)).expand := by
  simp only [expand_ssubst, Cmp.ssubst_ssubst]

theorem subst_ssubst (u : Comp d S Γ (some P) Q) (t : Comp d S Γ Δ P)
    (σ : SSA.EEC.Subst Γ Ξ) :
    ((u.ssubst t).subst σ).expand = ((u.subst σ).ssubst (t.subst σ)).expand := by
  simp only [expand_subst, expand_ssubst, Cmp.ssubst_subst]

theorem interp_ssubst {M : ElgotModel V} (I : SSA.EEC.Interp S M)
    (u : Comp d S Γ (some P) Q) (t : Comp d S Γ Δ P) :
    I.interpC (u.ssubst t).expand = M.comp (I.interpC t.expand) (I.interpC u.expand) := by
  rw [expand_ssubst, SSA.EEC.Interp.interpC_ssubst]

end Comp
end SSA.Indexed
