module

public import Silmaril.Calculi.CompiledInstitution.Exits.Images

import Silmaril.SSA.Krishnaswami.Ord.DeadLet.Thms

public section
namespace Silmaril.SSA.CompiledInstitution.Exits.Proofs

open _root_.SSA (Sig Eff Ctx Tm LTm Rgn Reg Lbl Var Ren Subst lty)
open _root_.SSA.Ord (Val Tmr SRgn)
open Calculi.SSABridge (toIter)
open Isotope.Morphism.IterSSA (compile)

variable {S : Sig} {Γ Δ L : Ctx S} {A : S.Ty} {K : S.LTy} {ε : Eff}

/-- The CPS compiler starts with a binding if its first computation
is a variable or unit. An iteration would introduce a CFG first. -/
private def Starts {ε : Eff} {Γ : Ctx S} {A : S.Ty} : Tm S ε Γ A → Prop
  | .var _ | .unit => True
  | .pop _ a | .eop _ a | .let_ a _ | .pair a _ | .letpair a _
  | .inl a | .inr a | .case a _ _ | .abort a => Starts a
  | .iter _ _ => False

private theorem starts_up (a : Tm S .pure Γ A) : Starts (a.up (ε := ε)) := by
  fun_induction a.up (ε := ε) <;> simp [Starts, *]

private theorem starts_subst (a : Tm S ε Γ A) (σ : Subst Γ Δ) (h : Starts a) :
    Starts (a.subst σ) := by
  induction a generalizing Δ <;> simp_all only [Tm.subst, Starts, starts_up]

private theorem starts_proj (x : Var L A) (t : Lbl S Γ K (lty L)) (h : Starts t.D) :
    Starts (LTm.proj x t).D := by
  induction x with
  | z => exact starts_subst _ _ h
  | s x ih => exact ih (.fst t) (starts_subst _ _ h)

private theorem starts_value (v : Val S Γ A) (ρ : Ren Γ Δ) (r : Reg S (A :: Δ) K)
    (h : Starts r.D) : Starts (v.tm.Cren ρ r).D := by
  induction v generalizing Δ <;> simp only [Val.tm, Tm.Cren]
  case var | unit =>
    rw [LTm.subst₁, LTm.D_subst]
    exact starts_subst _ _ h
  case pair a b ia ib => exact ia _ _ (ib _ _ (by simp only [LTm.D, Starts, starts_up]))
  case inl v ih | inr v ih => exact ih _ _ (by simp only [LTm.D, Starts, starts_up])

private theorem starts_tmr (τ : Tmr S Γ L) : Starts τ.rgn.tr.D := by
  cases τ with
  | br x v => exact starts_subst _ _ (starts_proj x .stoup True.intro)
  | case v _ _ => exact starts_value v _ _ (by simp only [LTm.D, Starts, starts_up])
  | abort v => exact starts_subst _ _ (starts_proj .z .stoup True.intro)

private theorem starts_strict (r : SRgn S Γ L) : Starts r.rgn.tr.D := by
  induction r with
  | tmr N τ W _ => exact starts_tmr τ
  | let_ v _ ih => exact starts_value v _ _ ih
  | pop p v _ _ => exact starts_value v _ _ (by simp only [LTm.D, Starts, starts_up])
  | eop f v _ _ =>
    simp only [SRgn.rgn, Rgn.tr, Tm.C, Tm.Cren, Tm.Cren_up]
    exact starts_value v _ _ (by simp only [LTm.D, Starts, starts_up])
  | letpair v _ _ => exact starts_value v _ _ (by simp only [LTm.D, Starts, starts_up])

private theorem starts_compile (a : Tm S ε Γ A) (h : Starts a)
    (ρ : Isotope.Morphism.IterSSA.Vars Empty Γ.length) (k : Region S) :
    ∃ x body, compile (toIter a) ρ k = .let₁ x body := by
  induction a generalizing k <;> simp only [toIter, compile]
  all_goals first | exact ⟨_, _, rfl⟩ | exact h.elim | apply_rules only [*]

theorem graph_entry {j : Interface S} (r : graph.image S j) :
    ∃ x body next, r.val = Isotope.LambdaSSA.Region.sequence (.let₁ x body) next := by
  obtain ⟨t, ht⟩ := (graph_image S j).subset r.property
  rw [← ht]
  obtain ⟨x, body, hb⟩ := starts_compile _ (starts_strict t) (Isotope.Morphism.IterSSA.Vars.identity _)
    (compile (Calculi.SSABridge.repack j.2.length j.1.length)
      (Isotope.Morphism.IterSSA.Vars.identity j.1.length).bind (.br 0 (.var 0)))
  exact ⟨x, body, _, congrArg (fun first => Isotope.LambdaSSA.Region.sequence first _) hb⟩

private theorem unit_iter :
    _root_.SSA.Eqv (Tm.iter (.unit : Tm S .imp Γ .unit) (.inl .unit)) .unit := by
  refine (_root_.SSA.Eqv.iter_beta _ _).trans ((.let_congr (.refl _) ?_ :
    _root_.SSA.Eqv _ (.let_ (.unit : Tm S .imp Γ .unit) .unit)).trans ?_)
  · exact (_root_.SSA.Eqv.case_beta_l _ _ _).trans (.let_eta _)
  · simpa only [Tm.up, Tm.subst₁, Tm.subst] using
      _root_.SSA.Eqv.let_beta (.unit : Tm S .pure Γ .unit) .unit

theorem entryLoop_eqv (r : Rgn S Γ L) :
    Rgn.Eqv (.let_ (.iter .unit (.inl .unit)) (r.ren Ren.wk)) r :=
  (Rgn.Eqv.let_congr_tm unit_iter _).trans (Rgn.let_dead .unit r)

end Silmaril.SSA.CompiledInstitution.Exits.Proofs
