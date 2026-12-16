module

public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.RawRuns
public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Loop
import Silmaril.SSA.MemoryDialects.Typed.Ownership.Thms
import Silmaril.Machine.MemInterface.V2.Sail.BlockBridge.Thms

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Proofs

open _root_.SSA _root_.SSA.Ref
open RaceUB
open MixedScheduler (Site site)

noncomputable section
open Silmaril.SSA.MemoryDialects.Typed (continuation)
open Silmaril.X86.MemoryModel.Tso

private abbrev Edge := (Protocol.schedule (raw (X := PUnit) 0)).Tr

private structure Boundary (l : SchedulerRA.Tree PUnit) (s : RawState PUnit) : Prop where
  trees : ∀ i, i = Thr.main ∨ i = .inl 3 → s.1.pool.tree i = some l
  lock : s.1.pool.lk.val 2 = some .free
  world : s.2 = start.2

private theorem actor_ok (r : Nat) : actor r = Thr.main ∨ actor r = .inl 3 := by
  unfold actor; split <;> simp

private theorem section_steps (l writing releasing : SchedulerRA.Tree PUnit) (hs : HasSupp l)
    (hl : l = SSA.Tree.node ⟨.inr .acquire, (2 : Nat)⟩ fun _ => writing)
    (hw : writing = SSA.Tree.node ⟨.inl (.inl .write), ((1 : Nat), Val.num 1)⟩ fun _ => releasing)
    (hr : releasing = SSA.Tree.node ⟨.inr .release, (2 : Nat)⟩ fun _ => l)
    (r : Nat) (s : RawState PUnit) (h : Boundary l s) :
    ∃ e, Boundary l e ∧ ∃ x y, Edge s (cycle r 0) x ∧ Edge x (cycle r 1) y ∧ Edge y (cycle r 2) e := by
  let i := actor r
  let t := Pool.tid 0 i
  have live : s.2.status t = .active := by
    rw [h.world]
    unfold t i
    rcases actor_ok r with eq | eq <;> rw [eq] <;> rfl
  have free : s.2.owner 2 = none := by rw [h.world]; rfl
  let world := {s.2 with owner := Function.update s.2.owner 2 (some t)}
  have take : Protocol.next s.2 t (.acquire 2) = some world := by simp [Protocol.next, live, free, world]
  have give : Protocol.next world t (.release 2) = some s.2 := by
    simp [Protocol.next, live, world, ← free]
  let x : RawState PUnit := (⟨(s.1.pool.setTree i writing).setLock 2 .held, s.1.known⟩, world)
  let y : RawState PUnit := (⟨x.1.pool.setTree i releasing, s.1.known⟩, world)
  let e : RawState PUnit := (⟨(y.1.pool.setTree i l).setLock 2 .free, s.1.known⟩, s.2)
  have node := (h.trees i (actor_ok r)).trans (congrArg some hl)
  have mem : x.1.pool.tree i = some writing :=
    St.tree_setTree_self (St.mem_threads.mpr ⟨_, node⟩) (continuation node .unit)
  rw [hw] at mem
  have rel : y.1.pool.tree i = some releasing :=
    St.tree_setTree_self (St.mem_threads.mpr ⟨_, mem⟩) (continuation mem .unit)
  rw [hr] at rel
  have held : y.1.pool.lk.val 2 = some .held := by simp [x, y, St.lk_setTree, St.lk_setLock]
  have begin : MixedScheduler.Issue 0 s.1 (.sync t (.acquire 2)) x.1 :=
    .acquire (i := i) node h.lock
  have store : MixedScheduler.Issue 0 x.1 (.mem (.store t 1 [1])) y.1 :=
    .mem (.write (i := i) (b := 1) mem)
  have release : MixedScheduler.Issue 0 y.1 (.sync t (.release 2)) e.1 :=
    .release (i := i) rel held
  refine ⟨e, ⟨?_, by simp [e, St.lk_setLock], h.world⟩, x, y, ?_, ?_, ?_⟩
  · intro j hj
    by_cases eq : j = i
    · subst j; exact St.tree_setTree_self (St.mem_threads.mpr ⟨_, rel⟩) hs
    · simpa only [e, y, x, St.tree_setLock, St.tree_setTree_of_ne eq] using h.trees j hj
  · exact ⟨⟨.inr (.acquire 2), (), begin, rfl, take⟩, trivial⟩
  · obtain ⟨cmd, b, _, _, obs, he⟩ := (BlockBridge.store_iff t 1 1 [.store t 1 [1]] [] _).mpr ⟨rfl, rfl⟩
    rw [← (List.cons.inj he).1] at obs
    exact ⟨⟨.inl cmd, b, ⟨_, obs, store⟩, live, rfl, obs⟩, trivial⟩
  · exact ⟨⟨.inr (.release 2), (), release, rfl, give⟩, trivial⟩

theorem alternating_control : ∃ q : Nat → RawState PUnit, q 0 = start ∧
    ∀ n, (Protocol.schedule (raw 0)).Tr (q n) (alternating n) (q (n + 1)) := by
  have init : Boundary loop start := ⟨worker_trees, by simp [start, site, workers, St.lk_setLock], rfl⟩
  obtain ⟨p, hp, _, step⟩ := chain (I := fun _ => Boundary loop) init
    (section_steps loop writing releasing loop_supported loop_unfold rfl rfl)
  let x n := (step n).choose
  let y n := (step n).choose_spec.choose
  have triple (n) : Edge (p n) (cycle n 0) (x n) ∧ Edge (x n) (cycle n 1) (y n) ∧
      Edge (y n) (cycle n 2) (p (n + 1)) := (step n).choose_spec.choose_spec
  let q n := match n % 3 with
    | 0 => p (n/3)
    | 1 => x (n/3)
    | _ => y (n/3)
  refine ⟨q, hp, fun n => ?_⟩
  have h := triple (n / 3)
  rcases show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega with a | b | c
  · simpa [q, alternating, a, show (n + 1) % 3 = 1 by omega, show (n + 1) / 3 = n / 3 by omega] using h.1
  · simpa [q, alternating, b, show (n + 1) % 3 = 2 by omega, show (n + 1) / 3 = n / 3 by omega] using h.2.1
  · simpa [q, alternating, c, show (n + 1) % 3 = 0 by omega, show (n + 1) / 3 = n / 3 + 1 by omega] using h.2.2

private theorem unchanged : writeMem (SchedulerRA.single 1 1) 1 [1] = SchedulerRA.single 1 1 := by
  funext x
  by_cases eq : x = 1
  · subst x; rfl
  · have miss := (RA.entry_none 1 [1] x).mpr (by unfold RA.InSpan; simp; omega)
    unfold writeMem
    rw [miss]
    rfl

theorem alternating_memory : Follows Protocol.step alternating (fun _ => SchedulerRA.single 1 1) := by
  intro n
  unfold alternating cycle
  split
  · rfl
  · have st := SCStep.store (SchedulerRA.single 1 1) (Pool.tid 0 (actor (n / 3))) 1 [1]
    rw [unchanged] at st
    exact st
  · rfl

private theorem mapped : Mapped workers.mem.heap alternating := by
  intro n t e eq
  unfold alternating cycle at eq
  split at eq <;> cases eq
  exact Finset.mem_singleton_self _

theorem workers_run :
    ∃ q c B, q 0 = start ∧ c 0 = workers ∧
      (∀ b, RawRuns b 0 q alternating (SchedulerRA.single 1 1)) ∧
      (∀ b p, Checked b p 0 (fun n => annotate 2 (q n)) alternating (fun _ => SchedulerRA.single 1 1)) ∧
      Linked 0 (fun n => annotate 2 (q n)) alternating (fun _ => SchedulerRA.single 1 1) c B ∧
      SSA.RAModelBridge.Diverges 0 workers ∧
      (SSA.Std.model Nat).Mt.withSched.Diverges (SSA.run workers.pool) workers.mem.heap := by
  obtain ⟨q, init, ctrl⟩ := alternating_control
  have inv : Invariant 0 2 (q 0) := init.symm ▸ workers_protected
  have sc : Runs .sc 0 (fun n => annotate 2 (q n)) alternating (fun _ => SchedulerRA.single 1 1) :=
    ⟨(annotate_path inv).mp ctrl, alternating_memory⟩
  have eq : SchedulerRA.agrees (SchedulerRA.single 1 1) workers.mem.heap := by
    intro x
    change (SSA.Heap.single 1 (.num 1)).val x = _
    by_cases hit : x = 1 <;> simp [SSA.Heap.single_val, SchedulerRA.single, SchedulerRA.value, hit]
  have res : Nom.supp workers.mem.heap ⊆ workers.known := by
    change Nom.supp (SSA.Heap.single (1 : Nat) (.num 1)) ⊆ {0,1,2,3}
    simp [SSA.Heap.supp_single, Val.supp_num]
  obtain ⟨c, B, hc, go⟩ := replay sc (c₀ := workers) (by rw [init]; rfl) eq
    (SSA.RAModelBridge.initial_wf _) res (.inl mapped)
  have div := diverges sc.1 go
  rw [hc] at div
  exact ⟨q, c, B, init, hc, fun _ => (raw_iff inv).mpr ⟨_, rfl, sc⟩,
    fun _ _ => checked_iff.mpr sc, go, div⟩

end
end Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Proofs
