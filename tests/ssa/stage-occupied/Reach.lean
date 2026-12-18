module

import Silmaril.SSA.StageOccupied.Thms
import all tests.ssa.«stage-occupied».Heap
import all tests.ssa.«stage-occupied».Trace
import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdStep.Thms
import Silmaril.SSA.StageForward.Entry.Thms
import Silmaril.SSA.StageForward.Thms
import Silmaril.SSA.StageReader.Initial.Thms
import Silmaril.SSA.StandardLazyBack.Heap.Thms
import all tests.ssa.«stage-forward».Heap
import all tests.ssa.«stage-link».Binding

/-! Occupied marked moves on Neel Krishnaswami's standard SC heap.
The body returns its input as feedback. The lower observer can change
its heap at address 0, and cannot collect any result. -/
namespace SSA.Pool.StageOccupied.Example
open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.Pool.StageLink.Binding (D S M R Y J J₀ Code)
open SSA.Pool.StageForward.Client (C one YN zero inside fit)
open SSA.V15c66f83.SC.Pool (cfg0 bigJoin_cfg0)
open scoped ProdAlg Pointwise
noncomputable section

local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

open StageForward (RealSt LazySt RestSt)
open StagePrefix (flagged)
abbrev At (θ : FinPerm ℕ) (bs : List (ℕ × ℕ)) (gh : BkGh ℕ)
    (y : RestSt S E) (u : RealSt S E ℕ) (v : LazySt S E ℕ) :=
  SSA.Vf590ad4c.SC.Pool.FwdAt M Std.Fml.sem E Heap.dom D Rs F (Sum.map id id) (Tree.go c) θ bs gh y u v

theorem boundary : StageReader.Next M Std.Fml.sem E Heap.dom J₀ J ∅ D c c id
    D Tbl.nil 0 0 emp none (old emp) 1 (D, full, emp) full := by
  have st : Start E D Tbl.nil 0 emp none emp :=
    ⟨named, Finset.mem_singleton_self _, Tbl.supports_nil, by simp [supp_emp],
      (fun _ h => nomatch h), fun π _ => NomSepAlg.smul_emp π⟩
  let u : StageForward.Full S E := (D, full, emp)
  have m : (sys M Std.Fml.sem E).move u true (D ∪ ∅ ∪ supp (emp : Heap ℕ), full, emp) :=
    EMove.mk (part := E.part) (q := emp) (q' := emp) (fit _) ⟨rfl, rfl, rfl, rfl, .inl rfl⟩
      (.quiet rfl) ⟨_, fit _⟩ (Finset.disjoint_empty_left _)
  rw [reservation _ (.inl rfl)] at m
  have inf : (sys M Std.Fml.sem E).Inf u := by
    refine ⟨(· = u), rfl, ?_⟩
    rintro _ rfl
    exact ⟨_, _, .refl _, m, rfl⟩
  exact StageReader.initial hyp (Finset.empty_subset _) (fun _ _ => Set.smul_set_univ)
    back subset_rfl zero inside st ⟨_, fit _⟩ inf

theorem initial : At 1 [] ⟨∅⟩ x u₀ l₀ := by
  have h := boundary.split
  change (let g := watch.part (old emp); let y := LzSt.start S Y g (old emp) D
    At 1 [] ⟨∅⟩ y (D, σ, (y.pool, g, old emp)) (D, one (Tree.bind (c 0) (Tree.rmap id)), .inl y)) at h
  rw [part] at h
  exact h

theorem occupied_pair :
    ∃ θ pre gh y v, T.Reach (flagged l₀ false) (flagged v true) ∧ At θ pre gh y (after emp) v := by
  have ok : SSA.V79f482db.SC.Pool.StageOk M Std.Fml.sem J ∅ D c c id D σ emp (old emp) := by
    have h := boundary.stage
    change SSA.V79f482db.SC.Pool.StageOk M Std.Fml.sem J ∅ D c c id D σ (watch.part (old emp)) (old emp) at h
    rw [part] at h
    exact h
  have response := (StageForward.Entry.observer ok forward initial mark).2.2.2
  obtain ⟨θ, pre, gh, y, t, v, tick, tail, agree, av⟩ := response
  obtain ⟨start, more⟩ := StagePrefix.gate_response (b := false) initial.toFwdAtW av.toFwdAtW agree path.1 tick tail
  have reachV : T.Reach (flagged l₀ false) (flagged v true) :=
    (Sys.Reach.move start).trans (Relation.ReflTransGen.mono (fun _ _ e => Or.inr ⟨false, e⟩) _ _ more)
  have reach : (sys M Std.Fml.sem L).Reach l₀ v :=
    (Sys.Reach.move tick).trans (Relation.ReflTransGen.mono (fun _ _ e => Or.inr ⟨false, e⟩) _ _ tail)
  have snd : Sound M Std.Fml.sem L l₀ := by
    have h := boundary.valid.mapped.sound
    change Sound M Std.Fml.sem L (D, one (Tree.bind (c 0) (Tree.rmap id)),
      .inl (LzSt.start S Y (watch.part (old emp)) (old emp) D)) at h
    rw [part] at h; exact h
  obtain ⟨π, ghost, w, step, _, _, aw⟩ :=
    SSA.Vf590ad4c.SC.Pool.fwdStepOk E fz Heap.dom D _ _ _ _ _ forward
      _ _ _ _ _ _ _ av returns (StageForward.Entry.copy av.toFwdAtW rfl)
      (StageValid.sound_safeActs snd reach) (fun ne => (ne rfl).elim)
  have gated : T.step (flagged v true) (flagged w true) := by
    cases step with
    | mk fits hs fresh =>
      exact EStep.mk (part := (L.gate fun _ => False).part) (q := (_, true)) fits hs fresh
  have good : ∀ i z p, pending.out.val i = some (z, p) → StageLink.Jr D J z p := by
    intro i z p ho
    by_cases e : i = 0
    · subst i
      have out : pending.out.val 0 = some (.inr 0, emp) := FMap.val_insert_self _ _ _
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ho.symm.trans out))
      exact ⟨D, subset_rfl, inside⟩
    · have no : pending.out.val i = none := FMap.val_insert_of_ne _ e _
      rw [no] at ho
      cases ho
  have fr : y.env.free = ∅ := by
    rw [aw.env]
    exact Finset.map_empty _
  have dst := StageForward.Entry.move forward aw rfl pendingFit collectObs collectMv ⟨_, cleared0⟩
    (Finset.disjoint_empty_left _) (fun _ _ _ => by rw [fr]; exact Finset.disjoint_empty_right _)
    (fun _ _ _ _ => by rw [fr]; exact Finset.disjoint_empty_right _) good (fun _ => noOut)
  rw [show supp (𝔸 := ℕ) (emp : R).1 = ∅ from supp_emp, Finset.union_empty, Finset.union_empty] at dst
  obtain ⟨π', bs, gh', z, s, r, edge, extra, ag, ar⟩ := dst
  obtain ⟨take, afterTake⟩ := StagePrefix.gate_response (b := true) aw.toFwdAtW ar.toFwdAtW
    ag path.2.2.1 edge extra
  exact ⟨π', bs, gh', z, r, ((reachV.trans (.step gated)).trans (.move take)).trans
    (Relation.ReflTransGen.mono (fun _ _ e => Or.inr ⟨false, e⟩) _ _ afterTake), ar⟩

end
end SSA.Pool.StageOccupied.Example
