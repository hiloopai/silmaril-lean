module

public import Silmaril.SSA.FairPools.Polling.Defs
import Silmaril.Proofs.SSA.FairPools.Polling.Loop

/-! Reach the published flag by a fresh fork and a release write. -/

public section
namespace SSA.FairPools.Polling.Proofs
open Nom RAModelBridge RAModelBridge.Spin FairPools.Spin
noncomputable section
variable {A : Type} [DecidableEq A] [Infinite A] {root a x : A}

abbrev publish (x : A) : Tree (thrSig A (RAModelBridge.Sig A)).R PUnit :=
  Tree.node ⟨.inl (.inl Std.SEOp.write), (x, Val.num 1)⟩ fun _ => background x

theorem unfold_background (x : A) :
    background x = Tree.node (load x) (fun _ => background x) := by
  unfold background
  conv_lhs => rw [Tree.dagger_fix, Tree.bind_node]
  congr 1
  funext v
  rw [Tree.ret_bind]
  rfl

theorem background_supported (x : A) : HasSupp (background x) := by
  refine ⟨{x}, fun π hπ => ?_⟩
  have he : π • x = x := hπ x (Finset.mem_singleton_self _)
  unfold background
  apply Tree.smul_dagger
  intro _
  erw [Tree.smul_node]
  change Tree.node (R := (thrSig A (RAModelBridge.Sig A)).R) (load (π • x))
    (fun _ => π • Tree.ret (Sum.inr PUnit.unit)) = _
  erw [he, Tree.smul_ret]
  rfl

theorem publish_supported (x : A) : HasSupp (publish x) := by
  obtain ⟨s, hs⟩ := background_supported x
  refine ⟨insert x s, fun π hπ => ?_⟩
  have he : π • x = x := hπ x (Finset.mem_insert_self _ _)
  unfold publish
  erw [Tree.smul_node]
  change Tree.node (R := (thrSig A (RAModelBridge.Sig A)).R)
    ⟨.inl (.inl Std.SEOp.write), (π • x, Val.num 1)⟩ (fun _ => π • background x) = _
  erw [he, hs π (fun y hy => hπ y (Finset.mem_insert_of_mem hy))]

theorem flag_supported (x : A) : HasSupp (flag x) := by
  obtain ⟨s, hs⟩ := supported x
  obtain ⟨t, ht⟩ := publish_supported x
  refine ⟨s ∪ t, fun π hπ => ?_⟩
  unfold flag
  erw [Tree.smul_node]
  congr 1
  funext y
  cases y with
  | inl _ => exact hs π (fun z hz => hπ z (Finset.mem_union_left t hz))
  | inr _ => exact ht π (fun z hz => hπ z (Finset.mem_union_right s hz))

omit [Infinite A] in
theorem reinstall (m : Memory A) (o : Owner A) : m.install o (m.view o) = m := by
  simp [Memory.install]

/-- A fresh joinable child's next tree replaces its initial tree. -/
theorem replace_child (s : Scheduler A PUnit) (a : A)
    (u v : Tree (thrSig A (RAModelBridge.Sig A)).R PUnit) :
    (s.addThr a u).setTree (.inl a) v = s.addThr a v := by
  rw [St.setTree_inl_some (σ := s.addThr a u) (FMap.val_insert_self _ _ _)]
  unfold St.addThr
  simp only [St.main_mk, St.thr_mk, St.lk_mk]
  congr 1
  apply FMap.ext_val
  funext b
  by_cases he : b = a <;> simp [he]

abbrev queued (root a x : A) : State A PUnit :=
  snap ((St.init (loop x)).addThr a (publish x)) FMap.empty
    (Memory.initial (Heap.single x (.num 0))) ({root, x} ∪ {a})

theorem writer_ready (h : root ≠ a) :
    Takes root (queued root a x) (.inl a) ∅ (afterWrite root a x 1) := by
  let s := St.init (loop x)
  have hu : (queued root a x).pool.tree (.inl a) = some (publish x) :=
    St.tree_addThr_self s a (publish_supported x)
  have hw := (stale_read a root x h).1
  refine ⟨_, _, _, _, .base hu hw (Finset.disjoint_empty_left _), Finset.disjoint_empty_left _, ?_⟩
  rw [Finset.union_empty]
  change afterWrite root a x 1 = snap ((s.addThr a (publish x)).setTree (.inl a) (background x))
    FMap.empty _ _
  rw [replace_child]
  rfl

theorem fork_write (root x : A) :
    ∃ a d, root ≠ a ∧ x ≠ a ∧ Takes root (startFlag root x) Thr.main {a} d ∧
      Takes root d (.inl a) ∅ (afterWrite root a x 1) := by
  let c := startFlag root x
  have ht : c.pool.tree Thr.main = some (flag x) := St.tree_init_main (flag_supported x)
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (supp c.pool ∪ supp c.mem.heap ∪ c.known)
  simp only [Finset.mem_union, not_or] at ha
  have hk : a ≠ root ∧ a ≠ x := by simpa [c, startFlag, snap] using ha.2
  let s := c.pool.setTree Thr.main (loop x)
  let d := snap (s.addThr a (publish x)) c.words c.mem (c.known ∪ {a})
  have hf : Takes root c Thr.main {a} d := by
    refine ⟨_, _, _, _, .fork ht ha.1.1 ha.1.2, Finset.disjoint_singleton_left.mpr ha.2, ?_⟩
    have he : c.mem.publish root (.inl a) = c.mem := reinstall c.mem (.inl a)
    change d = snap (s.addThr a (publish x)) c.words (c.mem.publish root (.inl a)) (c.known ∪ {a})
    rw [he]
  exact ⟨a, d, Ne.symm hk.1, Ne.symm hk.2, hf, writer_ready (Ne.symm hk.1)⟩

end
end SSA.FairPools.Polling.Proofs
