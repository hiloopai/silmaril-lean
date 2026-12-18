module

import Silmaril.SSA.StageObservers.Thms
import Silmaril.SSA.LocalDivergence.Runs.LockBudget.Thms
import all tests.ssa.«stage-observers».Lock

/-! Put the entire lock program in one body to test the assumptions
of the reduction on Neel Krishnaswami's SC heap with choice. -/

namespace SSA.Pool.StageObservers.Lock

open Nom SepAlg SSA.Designated.SC.Std LockBudget
open SSA.Designated.Ref (Model)
open scoped Pointwise ProdAlg
noncomputable section

attribute [local instance] SplitJoin.nominalFormula SplitJoin.nominalTokens SplitJoin.sepOwned

abbrev c : LockBudget.Stage → (thr ℕ).Tr (Unit ⊕ LockBudget.Stage) := Tree.dagger (Tree.lift LockBudget.body)
abbrev J (_ : Finset ℕ) : Set (LockBudget.Stage × SplitJoin.Owned) := {z | z.2 = share false}

-- The outer body only has left results. The inner unbounded service
-- is exactly the existing program. Activity counts steps, not rounds.
private theorem program (a : LockBudget.Stage) : Tree.dagger c a = LockBudget.run a := by
  rw [Tree.dagger_fix, c, Tree.dagger_lift, Tree.bind_assoc]
  simp only [Tree.ret_bind, Sum.elim_inl, Tree.bind_ret]

private theorem hyp : UnifHypR (model ℕ).Mt (thr ℕ).sem J J names c c id := by
  have w := Heap.w1 (𝔸 := ℕ)
  have pers := Model.mt_persAct (I := model ℕ) SSA.Std.localActD16 w
  have eqv := Model.mt_equivariant (I := model ℕ) SSA.Std.equivariantD16
  have ni := Model.mt_noInvent (I := model ℕ) SSA.Std.noInventD16 w
  have val (a : LockBudget.Stage) : ValidRuns (model ℕ).Mt (thr ℕ).sem
      (fun L => sumPost Set.univ (J L)) (fun _ => ∅) names (c a) (share false) := by
    have orig := (validity a).conseq (fun _ => Set.subset_univ _) (fun _ => subset_rfl)
    have left := validRuns_dagger_lift w pers eqv ni (thr ℕ).sem_smul orig
    refine left.conseq ?_ (fun _ => subset_rfl)
    rintro _ ⟨x, p⟩ ⟨y, rfl⟩
    exact True.intro
  have fs : FunSupports (↑names : Set ℕ) c := fun π fix a => (val a).sup π fix
  refine ⟨w, pers, eqv, ni, (thr ℕ).sem_smul, fun _ _ _ => subset_rfl, fun _ _ _ => subset_rfl,
    fs, fs, fun _ _ _ => rfl, ?_, ?_, fun _ _ _ h => h⟩ <;>
    rintro K a p sub _ rfl <;> exact (val a).mono sub

/-- A supported invariant input with a real need for the principal.
The identity comparison witnesses the other hypotheses of the reduction. -/
theorem inhabited :
    let σ := Cfg.one table 2 (Tree.dagger c .extra) (share false) none
    UnifHypR (model ℕ).Mt (thr ℕ).sem J J names c c id ∧
    StageForward.Compare (model ℕ).Mt (thr ℕ).sem J names c c id ∧
    Supports (↑names : Set ℕ) LockBudget.Stage.extra ∧ (.extra, share false) ∈ J names ∧
    Start observer names table 2 (share false) none .wait ∧ Fits (thr ℕ).sem σ (observer.part .wait) ∧
    Noncollecting observer ∧ system.Inf (names, σ, .wait) ∧
    NeedsPrincipal (model ℕ).Mt (thr ℕ).sem observer 2 (names, σ, .wait) := by
  rw [program]
  refine ⟨hyp, ?_, fun _ _ => rfl, rfl, start, fits_payload _ _, necessary⟩
  intro K a p sub sup mem
  have read : (Tree.rmap id : Unit ⊕ LockBudget.Stage → (thr ℕ).Tr (Unit ⊕ LockBudget.Stage)) = Tree.ret := by
    funext x
    cases x <;> rfl
  rw [read, Tree.bind_ret]
  exact LeR.refl ((hyp.hc K a p sub sup mem).conseq (fun _ => Set.subset_univ _) (fun _ => subset_rfl))

/-- The principal is needed but one outer round suffices.
Every positive cutoff has the very same marked run. -/
theorem everyWidth (n : ℕ) (d : LockBudget.Stage → (thr ℕ).Tr Unit) :
    Infs (model ℕ).Mt (thr ℕ).sem observer names
      (Cfg.one table 2 (Tree.cutOff c d (n + 1) .extra) (share false) none) .wait := by
  have same : Tree.cutOff c d (n + 1) .extra = LockBudget.run .extra := by
    rw [Tree.cutOff_succ, c, Tree.dagger_lift, Tree.bind_assoc]
    simp only [Tree.ret_bind, Sum.elim_inl, Tree.bind_ret]
  rw [same]
  exact necessary.2.1

end
end SSA.Pool.StageObservers.Lock
