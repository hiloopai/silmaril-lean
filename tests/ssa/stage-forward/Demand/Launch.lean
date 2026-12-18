module

import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdEnvLem.Thms
import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdCont.Thms
import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdStep.Thms
import Silmaril.SSA.StageForward.Thms
import Silmaril.SSA.StageValid.Collection.Thms
import all tests.ssa.«stage-batch».Delayed
import all tests.ssa.«stage-batch».Heap
import all tests.ssa.«stage-forward».Demand.Boundary
import all tests.ssa.«stage-forward».Demand.Trace
import all tests.ssa.«stage-forward».Demand.Transitions
import all tests.ssa.«stage-forward».Heap
import all tests.ssa.«stage-link».Binding

/-! Guarded responses for the delayed observer on Neel Krishnaswami’s SC heap. -/

namespace SSA.Pool.StageForward.Client.Demand

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.Pool.StageLink.Binding (D Y S M Code R J J₀)
open SSA.V15c66f83.SC.Pool (cfg0 bigJoin_cfg0)
open StageBatch.Example (demand watch wait y result sent send collect repeated waitPart)
open scoped ProdAlg Pointwise
noncomputable section
local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

open SSA.Vf590ad4c.SC.Pool (fwdStepOk fwdMoveContOk)

abbrev x₀ := LzSt.start S Y (emp : R) wait D
abbrev L := Env.lazyOf M Std.Fml.sem demand D (StageLink.Rs D J c id) (fun _ => False)

-- Krishnaswami's strong split relation, restricted to the concrete states
-- before the rest returns. At the first two the lazy observer is unchanged.
private def I : Rel S demand ℕ ℕ := fun θ bs gh x r l =>
  SSA.Vf590ad4c.SC.Pool.FwdAt M Std.Fml.sem demand Heap.dom D (StageLink.Rs D J c id) (fun _ => False)
    (Sum.map id id) (Tree.go c) θ bs gh x r l ∧
    (r = u₀ ∨ r = u₁ ∨ r = u₂) ∧ (r.2.2.1.pool = FMap.empty → x = x₀)

private theorem respond : Responses M Std.Fml.sem demand Heap.dom D (StageLink.Rs D J c id)
    id c (StageLink.Jr D J) I := by
  refine ⟨fun _ _ _ _ _ _ h => h.1.toFwdAtW, ?_, ?_⟩
  · rintro θ bs gh x r r' l ⟨both, phase, atStart⟩ hs safe guard
    obtain ⟨rfl, rfl⟩ := stepOnly phase hs
    have hx := atStart rfl
    have copied : CopyKept θ bs x σ pending := by
      rw [hx]
      constructor <;> intro a ha <;> exact (Finset.notMem_empty a (Finset.mem_sdiff.mp ha).1).elim
    obtain ⟨θ', gh', v, hs', _, _, after⟩ :=
      fwdStepOk demand fz Heap.dom D _ _ _ _ _ forward _ _ _ _ _ _ _ both hs copied safe guard
    exact ⟨θ', gh', v, hs', after, .inr (.inl rfl), fun _ => hx⟩
  · rintro θ bs gh x r r' l b ⟨both, phase, atStart⟩ hm good ok stays out
    obtain ⟨rfl, rfl, rfl⟩ := moveOnly phase hm ok
    have hx := atStart rfl
    have dst := fwdMoveContOk demand fz Heap.dom D _ _ _ _ _ forward
      θ bs gh x D pending cleared u₁.2.2 u₂.2.2 ∅ ∅ 0 (.inl y) emp none emp l false
      both pendingFit exitThr Bool.false_ne_true exitMove ⟨_, clearedFit⟩ (Finset.disjoint_empty_left _)
      (fun _ _ _ => by rw [hx]; exact Finset.disjoint_empty_right _) good ok stays out
    rw [show supp (𝔸 := ℕ) (emp : R).1 = ∅ from supp_emp, Finset.union_empty, Finset.union_empty] at dst
    obtain ⟨θ', pre, gh', x', s, l', edge, tail, agree, after⟩ := dst
    exact ⟨θ', pre, gh', x', s, l', edge, tail, agree, after, .inr (.inr rfl),
      fun no => (failedGuards.2.1 no).elim⟩

open StagePrefix (flagged)

abbrev LG := L.gate fun _ => False
abbrev l₀ : LazySt S demand ℕ := (D, one (Tree.bind (c 0) (Tree.rmap id)), .inl x₀)

private theorem initialPair : I 1 [] ⟨∅⟩ x₀ u₀ l₀ := by
  have initial := start.split
  change (let g := watch.part wait; let x := LzSt.start S Y g wait D
    SSA.Vf590ad4c.SC.Pool.FwdAt M Std.Fml.sem demand Heap.dom D (StageLink.Rs D J c id) (fun _ => False)
      (Sum.map id id) (Tree.go c) 1 [] ⟨∅⟩ x (D, σ, (x.pool, g, wait))
      (D, one (Tree.bind (c 0) (Tree.rmap id)), .inl x)) at initial
  rw [waitPart] at initial
  exact ⟨initial, .inl rfl, fun _ => rfl⟩

/-- Every positive width has a genuine guarded split simulation, including
the return step and exit collection. The rest return is outside its guards. -/
theorem launch (n : ℕ) (pos : 0 < n) :
    Launch M Std.Fml.sem demand Heap.dom D J c id D Tbl.nil 0 0 emp none wait n := by
  unfold Launch
  dsimp only
  rw [batchEq n pos, waitPart]
  exact ⟨I, respond, initialPair⟩

/-- The obstruction occurs at a reachable strong endpoint, after both
the round step and the exit collection have actually been matched. -/
theorem matched :
    ∃ v θ bs gh x, (sys M Std.Fml.sem LG).Reach (flagged l₀ false) (flagged v false) ∧
      SSA.Vf590ad4c.SC.Pool.FwdAt M Std.Fml.sem demand Heap.dom D (StageLink.Rs D J c id)
        (fun _ => False) (Sum.map id id) (Tree.go c) θ bs gh x u₂ v := by
  have sound : Sound M Std.Fml.sem L l₀ := by
    unfold l₀ x₀
    rw [← waitPart]
    exact start.valid.mapped.sound
  have safe := StageValid.sound_safeActs sound (.refl _)
  obtain ⟨_, hs, rfl⟩ := (gate_sim (E₀ := P) (fun _ => False)).step _ _ _ rfl sentExit
  obtain ⟨θ, gh, w, step, after⟩ := respond.step _ _ _ _ _ u₁ _ initialPair hs safe (fun h => (h rfl).elim)
  have good : ∀ s z p, pending.out.val s = some (z, p) → StageLink.Jr D J z p := by
    intro s z p out
    by_cases e : s = 0
    · subst s
      have h : pending.out.val 0 = some (.inl y, emp) := FMap.val_insert_self _ _ _
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (out.symm.trans h))
      exact ⟨D, subset_rfl, True.intro⟩
    · have h : pending.out.val s = none := FMap.val_insert_of_ne _ e _
      rw [h] at out
      cases out
  obtain ⟨θ', pre, gh', x, s, v, edge, tail, agree, dst⟩ := respond.move _ _ _ _ _ _ _ _ after
    resumeExit good rfl (fun h => (h rfl).elim) (fun _ => noOut)
  have beginStep : (sys M Std.Fml.sem LG).step (flagged l₀ false) (flagged w false) := by
    cases step with
    | mk fits hs fresh => exact EStep.mk (part := LG.part) (q := (l₀.2.2, false)) fits hs fresh
  obtain ⟨edge', tail'⟩ := StagePrefix.gate_response (b := false) after.1.toFwdAtW
    dst.1.toFwdAtW agree path.2.1 edge tail
  have steps : (sys M Std.Fml.sem LG).Reach (flagged s false) (flagged v false) :=
    Relation.ReflTransGen.mono (fun _ _ h => Or.inr ⟨false, h⟩) _ _ tail'
  exact ⟨v, θ', pre, gh', x, ((Sys.Reach.step beginStep).trans (.move edge')).trans steps, dst.1⟩

end
end SSA.Pool.StageForward.Client.Demand
