module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Thms

/-! Public clients of the two-worker correspondence for Neel Krishnaswami's SSA-v2.
The live frame block at 9 separates the two fresh addresses. -/

namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Regression

open _root_.SSA (Val FMap)
open _root_.SSA.Nom _root_.SSA.RAV
open Silmaril.X86.MemoryModel.Tso (Execution xembed)
open LifetimeOwnership RaceUB
open SchedulerRA (value)

private def frame : History := wr FMap.empty 9 5 (by decide) (value 42) .zero
private def heap : Alloc.Heap := ⟨SchedulerRA.single 9 42, ⟨[⟨⟨9, 1⟩, 1, 6⟩], 7⟩⟩
private def result : Alloc.Heap := ⟨heap.bytes, ⟨heap.table.live, 9⟩⟩
private def trace := word 8 10 7 20 30 1

private theorem fresh {x : Nat} (ne : x ≠ 9) : Fresh (initial .zero frame) x := by
  refine fresh_initial.2 ⟨by simp [SSA.RA.View.supp_zero], fun hx => ?_⟩
  have e := supp_wr_subset FMap.empty 9 5 (by decide) (value 42) .zero hx
  dsimp only [value] at e
  simp [FMap.supp_empty, SSA.RA.View.supp_zero, Val.supp_num, ne] at e

private theorem names : Names (initial .zero frame) 8 10 20 30 :=
  ⟨by decide, by decide, fun x hx => fresh (by simp at hx; grind)⟩

private theorem bytes : SchedulerRA.agrees heap.bytes (SSA.RAV.erase frame) := by
  intro x
  rw [frame, erase_wr, erase_empty]
  change (if x = 9 then some (value 42) else none) = (if x = 9 then some 42 else none).map value
  split <;> rfl

private theorem compatible {x : Nat} (ne : x ≠ 9) (room : heap.table.room ⟨x, 1⟩ 1) :
    Handoff.Compatible (SSA.RAV.erase frame) heap x :=
  ⟨bytes, by dsimp only [heap, Alloc.Table.Valid, Alloc.Layout.fits]; simp,
    fun hx => (fresh ne).2 (supp_erase_subset frame hx), room⟩

private theorem left : Handoff.Compatible (SSA.RAV.erase frame) heap 8 := compatible (by decide) (by decide)
private theorem right : Handoff.Compatible (SSA.RAV.erase frame) heap 10 := compatible (by decide) (by decide)

/-- The entire history fails currency even at entry. -/
theorem stale_frame : ¬ Cur .zero frame := by
  intro h
  have seen := (h _ _ (wr_val_self ..)).2
  rw [Hist.lastTs_one] at seen
  simp at seen

theorem sail_run : Checked frame heap trace result :=
  (checked_iff left right names 1).2 ⟨rfl, rfl⟩

theorem actual_runs :
    (∃ z s, Execution (Offer 0) (Workers.entry (SSA.RAV.erase frame) heap) trace z ∧
      Execution Protocol.RAStep (Protocol.RAState.embed (RA.initial heap.bytes)) (trace.map Event.action) s ∧
      result = z.ledger.heap (RA.finalMem s.bytes)) ∧
    (∃ z m, Execution (Offer 0) (Workers.entry (SSA.RAV.erase frame) heap) trace z ∧
      Execution Buffered (xembed heap.bytes) trace (xembed m) ∧ result = z.ledger.heap m) ∧
    Observed .zero frame (binders trace) (.num 1) frame :=
  ⟨(backing_iff bytes).2 sail_run, (drained_iff bytes).2 sail_run,
    ((correspondence left right names).1 ⟨sail_run, rfl⟩).1⟩

theorem concrete_exit :
    RPoolExits (mach Nat) (SSA.RAGhostFree.target program, Views.init .zero) frame
      {20, 8, 10, 30} (.num 1) frame := by
  obtain ⟨σ, U, run, done⟩ := actual_runs.2.2
  have eq : (binders trace).foldr (· ∪ ·) ∅ = {20, 8, 10, 30} := by
    rw [binder_union]
    change [20, 8, 10, 30].toFinset = _
    simp
  rw [← eq]
  exact RAVLifetime.exits run done

theorem sparse_times :
    ∃ σ, Runs (SSA.RAGhostFree.target program) (initial .zero frame) trace σ
      (initial (((SSA.RA.View.zero : View).set 8 23).set 10 11) frame) ∧ σ.Done (.num 1) :=
  (runs_iff (n := 7) (v := 1) names).2
    ⟨rfl, ⟨23, by decide⟩, ⟨4, by decide⟩, ⟨11, by decide⟩, by decide, rfl⟩

theorem wrong_reply (k : Alloc.Heap) (g : History) :
    ¬ Checked frame heap (word 8 10 7 20 30 0) k ∧ ¬ Observed .zero frame (binders trace) (.num 0) g :=
  ⟨fun h => absurd ((checked_iff left right names 0).1 h).1 (by decide),
   fun h => absurd ((observed_iff (n := 7) names).1 h).1 (by decide)⟩

theorem retired_tickets :
    result.check (Cell.mk 8 7).ticket .read 1 = .error (.ub .stale) ∧
    result.check (Cell.mk 10 8).ticket .write 1 = .error (.ub .stale) :=
  let dead := spent left right names sail_run
  ⟨Alloc.dead_check _ _ _ _ dead.1, Alloc.dead_check _ _ _ _ dead.2⟩

/-- This prefix exists on the concrete RAV machine. Adding the child's
acknowledgement will leave both its state and this binder list unchanged. -/
theorem waiting_run :
    ∃ τ z, Execution Step ((SSA.RAGhostFree.target program, Views.init .zero), frame)
      (binders (trace.take 8)) ((τ, (z : Data).views), z.mem) := by
  obtain ⟨_, _, _, path, _⟩ := (checked_iff_coupled left right names).1 sail_run
  have eq : trace.take 8 ++ trace.drop 8 = trace := List.take_append_drop ..
  change Coupled _ _ _ _ trace _ _ _ _ at path
  rw [← eq] at path
  obtain ⟨_, _, τ, z, start, _⟩ := path.split
  exact ⟨τ, z, project start.forget.2.2.1⟩

/-- Every such raw prefix recovers the same endpoint after the Sail finish.
At this cut the probe fails even though the scheduler is fault-free. -/
theorem waiting_state {τ : Pool (Val Nat)} {z : Data}
    (go : Execution Step ((SSA.RAGhostFree.target program, Views.init .zero), frame)
      (binders (trace.take 8)) ((τ, z.views), z.mem)) :
    (∃ k, Checked frame heap (trace.take 9) k ∧ SchedulerRA.agrees k.bytes (SSA.RAV.erase z.mem)) ∧
    (mach Nat).step ⟨.read, ((10 : Nat), z.view 0)⟩ z.mem = none ∧
    ¬ RPoolFault (mach Nat) (τ, z.views) z.mem := by
  obtain ⟨q, k, path⟩ := (prefix_iff_coupled left right names (List.take_prefix 9 trace)).1 go
  obtain ⟨offers, calls, _, eq⟩ := path.forget
  have good : ¬ RPoolFault (mach Nat) (τ, z.views) z.mem := fun fault =>
    no_faults .zero frame ⟨_, _, reaches go, fault⟩
  change Coupled _ _ _ _ (Workers.first ⟨8, 7⟩ 20 ++ (transfer ⟨10, 8⟩ 30 1).take 4) _ _ _ _ at path
  obtain ⟨_, _, _, _, _, part⟩ := path.split
  exact ⟨⟨k, ⟨q, offers, calls⟩, eq⟩, waiting_read (by decide) part.forget.2.2.1.2, good⟩

theorem no_reuse (k : Alloc.Heap) : ¬ Checked frame heap (word 8 8 7 20 30 1) k := by
  rintro ⟨_, offers, _⟩
  have h : [20, 8, 8, 30].Nodup := (fresh_binders offers).1
  simp at h

private def start : Data := initial .zero frame
private def born := start.stamp 0 10 0 ⟨4, by decide⟩
private def worker := born.spawn 0 30
private def written := worker.stamp 30 10 1 ⟨11, by decide⟩

/-- A memory probe, deliberately bypassing the parent's pending join. -/
theorem premature_read :
    (mach Nat).step ⟨.read, ((10 : Nat), written.view 0)⟩ written.mem = none := by
  have stale : (written.view 0).ts 10 = 4 := by
    change ((SSA.RA.View.zero : View).set 10 4).ts 10 = 4
    simp
  apply step_read_race (wr_val_self worker.mem 10 11 (by decide) (value 1) (worker.view 30))
  rw [Hist.lastTs_one, stale]; decide

theorem transfer_repairs :
    ∃ p, SSA.SepAlg.Join p frame written.mem ∧ (SSA.RAV.erase p).val 10 = some (value 1) ∧
      Cur (written.view 30) p ∧ Cur ((written.join 0 30).view 0) p := by
  have f := fresh (x := 10) (by decide)
  have alloc : Reply start (.alloc 0 ⟨10, 8⟩ 0) born := (alloc_iff f).2 ⟨⟨4, by decide⟩, rfl⟩
  have child := holds_spawn (after_alloc f alloc) (j := 30) (by decide)
  have view : (worker.view 30).ts 10 = 4 := by
    rw [worker, view_spawn _ _ _ (by decide)]
    change ((SSA.RA.View.zero : View).set 10 4).ts 10 = 4
    simp
  have write : Reply worker (.write 30 ⟨10, 8⟩ 1) written :=
    (write_iff child).2 ⟨⟨11, by decide⟩, by change (worker.view 30).ts 10 < 11; rw [view]; decide, rfl⟩
  obtain ⟨p, split, seen, payload⟩ := current (after_write child write)
  refine ⟨p, split, payload, seen, ?_⟩
  rw [view_join _ _ _ (by decide) (by decide)]
  exact seen.mono (SSA.RA.View.le_sup_right _ _)

/-- The initial view alone can reserve a name absent from the heap. -/
theorem hidden_name : ¬ Fresh (initial ((SSA.RA.View.zero : View).set 8 1) frame) 8 := by
  intro h
  have bad := SSA.RA.View.ts_eq_zero (fresh_initial.1 h).1
  simp at bad

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Regression
