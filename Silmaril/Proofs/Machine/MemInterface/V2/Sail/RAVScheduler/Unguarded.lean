module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Workers
import Silmaril.Machine.MemInterface.V2.Sail.BlockBridge.Thms
import Silmaril.SSA.Krishnaswami.Model.Node.Thms

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Proofs

open _root_.SSA (Thr St)
open SSA.Pool (tid)
open Silmaril.X86.MemoryModel.Tso RaceUB InfiniteScheduler
open SchedulerRA (value agrees)
variable {X : Type} [SSA.Nom.Nominal Nat X] {root lock : Nat}
  {c d : Config X} {z : Tick} {u v : Mem}

private theorem writer_ok : SSA.HasSupp writer :=
  SSA.Tree.finSupp_node_const _ (SSA.Tree.finSupp_ret _)

private theorem reader_ok : SSA.HasSupp reader :=
  SSA.Tree.finSupp_node_const _ (SSA.Tree.finSupp_ret _)

private theorem parent : naked.1.pool.tree Thr.main = some writer := by
  change ((St.init writer).addThr 3 reader).tree Thr.main = _
  rw [St.tree_addThr_of_ne (show Thr.main ≠ Sum.inl (3 : Nat) from fun bad => nomatch bad)]
  exact St.tree_init_main writer_ok

private theorem child : naked.1.pool.tree (.inl 3) = some reader :=
  St.tree_addThr_self _ _ reader_ok

theorem naked_aligned :
    Aligned 0 2 naked (SchedulerRA.single 1 0) ravNaked := by
  refine ⟨pair_matches writer_ok reader_ok, ?_, ?_⟩
  · change agrees _ (SSA.RAV.erase (SSA.RAV.ofHeap zeroHeap))
    rw [SSA.RAV.erase_ofHeap]
    intro x
    by_cases hit : x = 1 <;> simp [zeroHeap, SSA.Heap.single_val, SchedulerRA.single, value, hit]
  · change SSA.RAV.Cur (ravNaked.views.lock 2) ravNaked.mem
    simp only [ravNaked, SSA.RAV.Views.lock_setLock_self]
    exact SSA.RAV.cur_ofHeap _

/-- Real typed requests with a feasible latest read. Conflict checking
already detects the race at the offer. -/
theorem naked_sail :
    (∃ y v, Protocol.RARuns (raw 0) naked y (SchedulerRA.single 1 0)
      (Visible.events [storeTick, readTick]) v) ∧
    Fault (Protocol.schedule (raw 0)) id .conflict Protocol.step naked (SchedulerRA.single 1 0) := by
  let x : RawState PUnit := (⟨naked.1.pool.setTree Thr.main (SSA.Tree.ret .unit), naked.1.known⟩, naked.2)
  let y : RawState PUnit := (⟨x.1.pool.setTree (.inl 3) (SSA.Tree.ret .unit), naked.1.known⟩, naked.2)
  have first : (Protocol.schedule (raw 0)).Tr naked storeTick x := by
    obtain ⟨cmd, r, _, _, obs, he⟩ := (BlockBridge.store_iff 0 1 1 [.store 0 1 [1]] [] _).mpr ⟨rfl, rfl⟩
    rw [← (List.cons.inj he).1] at obs
    exact ⟨⟨.inl cmd, r, ⟨_, obs, .mem (.write (i := Thr.main) (b := 1) parent)⟩, rfl, rfl, obs⟩, trivial⟩
  have last : (Protocol.schedule (raw 0)).Tr x readTick y := by
    obtain ⟨cmd, r, _, _, obs, he⟩ := (BlockBridge.load_iff 3 1 [.load 3 1 [1]] [] _).mpr ⟨1, rfl, rfl⟩
    rw [← (List.cons.inj he).1] at obs
    have node : x.1.pool.tree (.inl 3) = some reader := child
    exact ⟨⟨.inl cmd, r, ⟨_, obs, .mem (.read (i := .inl 3) node)⟩, rfl, rfl, obs⟩, trivial⟩
  have sched : Visible.Runs (Protocol.schedule (raw 0)) naked (Visible.events [storeTick, readTick]) y :=
    ⟨_, .stepL first (.stepL last .refl), rfl⟩
  let v := writeMem (SchedulerRA.single 1 0) 1 [1]
  have sc : Execution Protocol.step (SchedulerRA.single 1 0) (Visible.events [storeTick, readTick]) v :=
    .cons (.store ..) (.cons (.load _ _ _ _ rfl) (.nil _))
  exact ⟨⟨y, v, Protocol.of_sc sched sc⟩, [.mem (.store 0 1 [1])], .mem (.load 3 1 [1]), y, v,
    sched, .cons (.store ..) (.nil _), rfl, rfl⟩

private theorem main_view : ravNaked.views.view Thr.main = SSA.RAV.vofHeap zeroHeap := rfl

private theorem child_view : ravNaked.views.view (.inl 3) = SSA.RAV.vofHeap zeroHeap := by
  simp only [ravNaked, SSA.RAV.Views.view_setLock, SSA.RAV.Views.view_setView_self]

theorem naked_store :
    ∃ d, Turn 0 ravNaked storeTick d := by
  have node := naked_aligned.code.trees Thr.main
  erw [parent, Option.map_some, writer, translate_write] at node
  have cur : SSA.RAV.Cur (ravNaked.views.view Thr.main) ravNaked.mem := SSA.RAV.cur_ofHeap _
  exact ⟨_, .write (i := Thr.main) (b := 1) node
    (write_later cur (Finset.mem_singleton_self _) 2 (by decide) (by simp [main_view, SSA.RAV.vofHeap_ts, zeroHeap]))⟩

private theorem no_read {d e : Config PUnit} (bad : SSA.RAF.CompactFault d.mem (d.views.view (.inl 3))
    (.read 1 (value 1))) (go : Turn 0 d readTick e) : False := by
  generalize eq : readTick = z at go
  cases go <;> simp [readTick] at eq
  next i a b f m V node step =>
    obtain ⟨id, rfl, rfl⟩ := eq
    have who : i = .inl 3 := by cases i <;> simp_all [tid]
    subst i
    obtain ⟨_, run, _⟩ := step
    exact Option.some_ne_none _ (run.symm.trans bad)

/-- Every possible write time stales the other thread. No alternative
clock choice can realize the designated successful two-turn word. -/
theorem naked_stale {d : Config PUnit} (go : Turn 0 ravNaked storeTick d) :
    SSA.RAV.RPoolFault (SSA.RAV.mach Nat) d.control d.mem ∧ ¬∃ e, Turn 0 d readTick e := by
  generalize eq : storeTick = z at go
  cases go <;> simp [storeTick] at eq
  next i a b f m V node step =>
    obtain ⟨id, rfl, rfl⟩ := eq
    have ne : Sum.inl (3 : Nat) ≠ i := by rintro rfl; cases id
    obtain ⟨O, run, mem⟩ := step
    obtain ⟨hist, found⟩ := SSA.RAV.exists_hist (m := ravNaked.mem) (l := 1) (Finset.mem_singleton_self _)
    obtain ⟨_, _, t, pos, _, later, _, rfl⟩ := SSA.RAV.write_mem found run mem (Finset.empty_subset _)
    have low : 1 < t := lt_of_le_of_lt (hist.firstTs_pos.trans_le hist.firstTs_le_lastTs) later
    have here := naked_aligned.code.trees (.inl 3)
    erw [child, Option.map_some, reader, translate_read] at here
    have bad : SSA.RAF.CompactFault (SSA.RAV.wr ravNaked.mem 1 t pos (value 1) (ravNaked.views.view i))
        ((ravNaked.views.setView i V).view (.inl 3)) (.read 1 (value 1)) := by
      apply SSA.RAV.race_read (SSA.FMap.val_insert_self ..)
      simpa [SSA.RAV.Views.view_setView_of_ne _ ne, child_view, SSA.RAV.vofHeap_ts, zeroHeap] using low
    exact ⟨.base ((St.tree_setTree_of_ne ne _).trans here) bad, fun ⟨_, turn⟩ => no_read bad turn⟩

theorem naked_fault :
    SSA.RAV.outR (SSA.RAV.mach Nat) ravNaked.control ravNaked.mem = none := by
  obtain ⟨d, go⟩ := naked_store
  have bad : SSA.RAV.RPoolFaults (SSA.RAV.mach Nat) ravNaked.control ravNaked.mem :=
    ⟨_, _, .step (turn_step go) (.refl ..), (naked_stale go).1⟩
  rw [SSA.RAV.outR, ite_eq_left bad]

end Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Proofs
