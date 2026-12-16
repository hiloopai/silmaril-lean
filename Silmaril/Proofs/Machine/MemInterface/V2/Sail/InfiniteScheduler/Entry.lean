module

public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Contracts
public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.RawGraph
public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Fork
import Silmaril.SSA.MemoryDialects.Typed.Ownership.Thms

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Proofs

open _root_.SSA _root_.SSA.Ref
open RaceUB
open MixedScheduler (Site site)

noncomputable section
open Silmaril.SSA.MemoryDialects.Typed (continuation)
open MixedScheduler (Issue)
variable {a : Nat} {y : RawState (Val Nat)} {w : Protocol.World Nat}

private theorem main_only {i : Thr Nat} {t : SchedulerRA.Tree (Val Nat)}
    (h : (allocated a).pool.tree i = some t) : i = Thr.main ∧ t = entryTree a := by
  cases i with
  | inl j =>
    have inside := St.inl_mem_threads.mp (St.mem_threads.mpr ⟨_, h⟩)
    simp [allocated, MixedScheduler.lockStart, RAModelBridge.start, RAModelBridge.startAt,
      St.thr_dom_setTree, St.thr_init, FMap.empty] at inside
  | inr u =>
    have eq := St.tree_setTree_self (St.main_mem_threads MixedScheduler.lockStart.pool)
      (continuation prog2_erased a)
    exact ⟨rfl, Option.some.inj (h.symm.trans eq)⟩

private theorem impossible {i : Thr Nat} {b : Sig.Act} {f : Sig.R b → SchedulerRA.Tree (Val Nat)}
    (node : (allocated a).pool.tree i = some (SSA.Tree.node b f)) (no : b.kind ≠ .inr .newlock) : False :=
  no (congrArg SSA.ActSig.Act.kind (SSA.Tree.node_act_inj (main_only node).2))

private theorem no_issue {act : Action Nat} {z : Site (Val Nat)}
    (h : Issue 0 (site (allocated a)) act z) : False := by
  cases h with
  | mem st =>
    cases st with
    | read node | write node => exact impossible node (fun bad => nomatch bad)
  | finish node ended =>
    rw [(main_only node).2] at ended
    unfold entryTree at ended
    exact SSA.not_ended_node (a := (⟨.inr .newlock, PUnit.unit⟩ : Sig.Act)) (fun bad => nomatch bad) ended
  | fork node _ _ | join node _ | acquire node _ | release node _ =>
    exact impossible node (fun bad => nomatch bad)

private theorem created {i : Nat} {z : Site (Val Nat)}
    (h : MixedScheduler.Local 0 (site (allocated a)) i z) : ∃ k, Invariant 0 k (z, w) := by
  cases h with
  | destroy node _ => exact (impossible node (fun bad => nomatch bad)).elim
  | @create i k f node _ _ =>
    obtain ⟨rfl, eq⟩ := main_only node
    cases SSA.Tree.node_inj eq
    refine ⟨k, initial ?_ ?_ ?_⟩
    · simp [site, allocated, MixedScheduler.lockStart, RAModelBridge.start, RAModelBridge.startAt]
    · simp [site, allocated, MixedScheduler.lockStart, RAModelBridge.start, RAModelBridge.startAt,
        St.thr_dom_setTree, St.thr_setLock, St.thr_init, FMap.empty]
    · have ht := St.tree_setTree_self (St.main_mem_threads (allocated a).pool) (continuation node k)
      exact (Option.some.inj ht).symm ▸ fork_protected a k

theorem first_tick {a : Nat} {y : RawState (Val Nat)} {w : Protocol.World Nat} {z : Tick}
    (h : (Protocol.schedule (raw 0)).Tr (site (allocated a), w) z y) :
    ∃ k, Invariant 0 k y ∧ (Protocol.schedule (MixedScheduler.program 0)).Tr
      (annotate k (site (allocated a), w)) z (annotate k y) := by
  obtain ⟨s, v⟩ := y
  cases z with
  | env => exact h.1.2.elim
  | effect =>
    obtain ⟨cmd, _, go, _⟩ := h.1
    cases cmd with
    | inl => obtain ⟨_, _, st⟩ := go; exact (no_issue st).elim
    | inr => exact (no_issue go).elim
  | silent i =>
    obtain ⟨⟨loc, eq⟩, live⟩ := h
    change w = v at eq
    subst v
    obtain ⟨k, good⟩ := created (w := w) loc
    exact ⟨k, good, ⟨⟨loc, rfl⟩, rfl⟩, live⟩

theorem prog2_prefix {a : Nat} {y : RawState (Val Nat)} {w : Protocol.World Nat}
    {es : List (Action Nat)} (h : Visible.Runs (Protocol.schedule (raw 0)) (site (allocated a), w) es y) :
    ∃ k, MixedScheduler.Scheduled 0 (annotate k (site (allocated a), w)) es (annotate k y) := by
  obtain ⟨zs, path, rfl⟩ := h
  cases path with
  | refl => exact ⟨0, [], .refl, rfl⟩
  | @stepL _ z u zs _ go rest =>
    obtain ⟨k, inv, st⟩ := first_tick go
    obtain ⟨_, ws, sched, eq⟩ := annotate_prefix inv ⟨zs, rest, rfl⟩
    refine ⟨k, z :: ws, .stepL st sched, ?_⟩
    cases z <;> simp [Visible.events, eq]

theorem prog2_drf (a : Nat) (w : Protocol.World Nat) {S : Type} (p : Policy)
    (step : S → Action Nat → S → Prop) (m : S) :
    ¬ Fault (Protocol.schedule (raw 0)) id p step (site (allocated a), w) m := by
  rintro ⟨pre, e, _, _, sched, _, _, bad⟩
  obtain ⟨_, go⟩ := prog2_prefix sched
  have clean := MixedScheduler.clean_offer (MixedScheduler.clean_word go p)
  simp [clean] at bad

theorem allocation (a : Nat) (ne : a ≠ 0) :
    RAModelBridge.Step 0 MixedScheduler.lockStart {a} (allocated a) ∧
      SchedulerRA.agrees (SchedulerRA.single a 0) (allocated a).mem.heap := by
  have hs : Nom.Supports (↑(∅ : Finset Nat) : Set Nat)
      (SSA.Tree.forget ((Std.prog2 (𝔸 := Nat)).den PUnit.unit)) := by
    simpa [Std.supp_punit] using SSA.Tree.forget_supports ((Std.prog2 (𝔸 := Nat)).supports_den PUnit.unit)
  have atMain := St.tree_init_main ⟨_, hs⟩
  have small : Nom.supp (𝔸 := Nat) MixedScheduler.lockStart.pool ⊆ ∅ := by
    apply Nom.supp_subset
    unfold MixedScheduler.lockStart RAModelBridge.start RAModelBridge.startAt
    refine St.supports_of ?_ ?_ (by simp [St.init, FMap.empty]) (by simp [St.init, FMap.empty])
    · rw [Option.some.inj atMain]; exact hs
    · simp [St.init, FMap.empty]
  refine ⟨⟨.base prog2_erased (.alloc ?_ (by simp [Val.supp_num]) rfl) ?_, ?_, rfl⟩, ?_⟩
  · change a ∉ Nom.supp (SepAlg.emp : SSA.Heap Nat)
    simp [NomSepAlg.supp_emp]
  · exact Finset.disjoint_singleton_left.mpr fun hm => by simpa using small hm
  · change Disjoint {a} (insert 0 (Nom.supp (SepAlg.emp : SSA.Heap Nat)))
    simp [NomSepAlg.supp_emp, ne]
  · intro x
    change ((SSA.Heap.empty : SSA.Heap Nat).set a (.num 0)).val x = _
    by_cases hit : x = a <;> simp [SSA.Heap.set_val, SSA.Heap.empty, SchedulerRA.single, SchedulerRA.value, hit]

theorem prog2_path {a : Nat} {q : Nat → RawState (Val Nat)} {k : Nat → Tick}
    (init : (q 0).1 = site (allocated a))
    (path : ∀ n, (Protocol.schedule (raw 0)).Tr (q n) (k n) (q (n + 1))) :
    ∃ l, ControlPath 0 (fun n => annotate l (q n)) k := by
  have eq : q 0 = (site (allocated a), (q 0).2) := Prod.ext init rfl
  have first := path 0
  rw [eq] at first
  obtain ⟨l, good, step⟩ := first_tick first
  have ctl : ControlPath 0 (fun n => annotate l (q n)) k := by
    have inv (n : Nat) : Invariant 0 l (q (n + 1)) := by
      induction n with
      | zero => exact good
      | succ n ih => exact (annotate_step ih (path (n + 1))).1
    rintro (_|n)
    · rw [← eq] at step; exact step
    · exact (annotate_step (inv n) (path (n + 1))).2
  exact ⟨l, ctl⟩

theorem prog2_finite {a : Nat} (ne : a ≠ 0) {q : Nat → RawState (Val Nat)}
    {k : Nat → Tick} {m : Nat → Silmaril.X86.MemoryModel.Tso.Mem}
    (init : (q 0).1 = site (allocated a)) (heap : m 0 = SchedulerRA.single a 0)
    (path : ∀ n, (Protocol.schedule (raw 0)).Tr (q n) (k n) (q (n + 1))) :
    ¬ Follows Protocol.step k m := by
  intro sc
  obtain ⟨l, ctl⟩ := prog2_path init path
  obtain ⟨alloc, bytes⟩ := allocation a ne
  have total := RAModelBridge.lock_total 0 (SSA.Heap.empty : SSA.Heap Nat)
  have cert := RAModelBridge.run_certified total.certified (.step alloc (.refl _))
  obtain ⟨_, _, _, _, _, _, _, res⟩ := cert.2
  have safe : ¬ RAModelBridge.Faults 0 (allocated a) := by
    rintro ⟨_, d, run, bad⟩
    exact total.safe ⟨_, d, .step alloc run, bad⟩
  obtain ⟨c, B, hc, links⟩ := replay (b := .sc) ⟨ctl, sc⟩ init.symm (heap ▸ bytes) cert.1 res (.inr safe)
  obtain ⟨I, h, go⟩ := (diverges ctl links).1
  rw [hc] at h
  apply total.finite
  refine ⟨fun d => d = MixedScheduler.lockStart ∨ I d, .inl rfl, ?_⟩
  rintro d (rfl | hd)
  · exact .inr ⟨_, _, alloc, .inr h⟩
  rcases go d hd with bottom | ⟨_, _, st, h'⟩
  · exact .inl bottom
  · exact .inr ⟨_, _, st,.inr h'⟩

end
end Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Proofs
