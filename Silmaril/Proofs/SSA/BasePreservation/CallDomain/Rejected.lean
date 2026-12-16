module

public import Silmaril.Proofs.SSA.BasePreservation.CallDomain.Caller
import Silmaril.SSA.BasePreservation.RootBeta.Thms

/-! Specialize to the disabled branch. The root contraction theorem
accepts any proposed typing, including proofs using active invariance. -/

public section
noncomputable section

namespace SSA.BasePreservation.CallDomain.Test.Proofs

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard Escape SepAlg
open Coarse (Data)
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N]

private abbrev plus : Subst args (Addr :: args) := Subst.ofRen Ren.wk
private def drop : Subst [] [Addr] := fun {_} i => nomatch i
private def choose : Subst (Addr :: args) [Addr] := (drop.cons (.inr .unit)).cons (.var .z)

private theorem chosen (a : N) : (model N).substEnv choose ((), a) = (on N, a) := by
  simp only [choose, Model.substEnv_cons, Model.val, Model.var]

private theorem keeps (δ : (model N).env [Addr]) :
    supp (𝔸 := N) ((model N).substEnv choose δ) = supp δ := by
  obtain ⟨⟨⟩, a⟩ := δ
  rw [chosen, supp_cons (on N) (A := Addr), supp_cons (I := model N) (Γ := []) (A := Addr),
    empty_support, Weakening.empty_support]

private theorem excludes (a : N) :
    emp ∉ (freshExit ((post N).substS plus.lift.lift)).sat ((on N, a), Val.name a) := by
  rw [freshExit_iff]
  rintro ⟨b, hb, he⟩
  change emp ∈ (post N).sat ((model N).substEnv plus.lift.lift (((on N, a), b), Val.name a)) at he
  rw [Model.substEnv_lift, Model.substEnv_lift, Model.substEnv_ofRen, Model.renEnv_wk] at he
  obtain rfl := Val.name.inj ((right_post _ _ _).mp he).1
  apply hb
  rw [supp_cons (on N) (A := Addr), supp_name]
  exact Finset.mem_union_right _ (Finset.mem_singleton_self _)

theorem impossible (μ : Mode) (ε : Fx) :
    ¬ Proven (.reg μ (.arr Data (freshExit ((post N).substS (Subst.ofRen (Ren.wk (A := Addr))).lift.lift)) .one)
      ((branch N).wk (A := Addr)) .emp ε) := by
  intro d
  let X := LTyR.arr Data (freshExit ((post N).substS plus.lift.lift)) Fx.one
  have h := der_subst (heapSubst N) d choose keeps
  change Proven (.reg μ (X.substS choose) (((branch N).wk).subst choose) .emp ε) at h
  rw [wk_eq_subst, subst_subst] at h
  let τ := plus.comp choose
  change Proven (.reg μ (X.substS choose) ((branch N).subst τ) .emp ε) at h
  have eq : (Tm.var .z : Tm sig .pure args flag).subst τ = .inr .unit := by
    simp only [τ, plus, choose, Subst.wk_comp_cons, Tm.subst, Tm.up_pure]
    rfl
  simp only [branch, RTm.subst, eq] at h
  have k := (RootBeta.ValueStep.contract (d := h) (.value (.inr _ _ _) (by simp only [RootBeta.valueHead]))).1
  simp only [RTm.subst₁, wk_eq_subst, subst_subst] at k
  obtain ⟨a⟩ := Infinite.nonempty N
  have hp := Coarse.issue_exit _ k (γ := ((), a)) rfl a
  change emp ∈ (freshExit ((post N).substS plus.lift.lift)).sat ((model N).substEnv choose ((), a), Val.name a) at hp
  rw [chosen] at hp
  exact excludes a hp

theorem no_last : ¬ Step (specs N) (HeapTypicality.effects N) Proven .replace (wk Addr (site N).equation) := by
  rw [← wk_subst]
  intro hh
  obtain ⟨ε, _, h⟩ := (Generation.last_subst_iff (site N) plus ((covered_of_noReplace left).substitute plus)
    ((covered_of_noReplace right).substitute plus)).mp hh
  apply impossible (N := N) .tot ε
  rw [wk_eq_subst]
  exact h

end SSA.BasePreservation.CallDomain.Test.Proofs
