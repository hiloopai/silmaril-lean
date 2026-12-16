module

public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Trace

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Proofs

open Silmaril.X86.MemoryModel.Tso RaceUB

variable {X : Type} [SSA.Nom.Nominal Nat X] {root : Nat}

open SSA.RAModelBridge (Access)
open SchedulerRA (value agrees mapped)

variable {c : Source X} {e : XEvent Nat} {σ : SSA.RAModelBridge.Scheduler Nat X} {u v : Mem}

private theorem store_agrees {w : SSA.Heap Nat} (h : agrees u w) (a : Nat) (b : Byte) :
    agrees (writeMem u a [b]) (w.set a (value b)) := by
  intro x
  by_cases hx : x = a
  · subst x; simp [SSA.Heap.set_val, writeMem, entryByte]
  · have miss : entryByte a [b] x = none :=
      (RA.entry_none ..).mpr (by unfold RA.InSpan; simp; omega)
    simp [SSA.Heap.set_val, writeMem, miss, hx, h x]

theorem mapped_of_safe (node : SchedulerRA.Issue root c.pool e σ)
    (safe : ¬ SSA.RAModelBridge.Fault root c) : mapped c.mem.heap e := by
  cases node with
  | @read i a b κ here =>
    change a ∈ c.mem.heap.dom
    by_contra absent
    apply safe
    refine .inl (.base here ((SSA.Std.mt_step .read a _).trans ?_))
    rw [SSA.Std.step_read, SSA.Heap.val_eq_none absent]; rfl
  | @write i a b κ here =>
    change a ∈ c.mem.heap.dom
    by_contra absent
    apply safe
    refine .inl (.base here ((SSA.Std.mt_step .write (a, value b) _).trans ?_))
    rw [SSA.Std.step_write, ite_eq_right absent]; rfl

theorem data_step (h : SchedulerRA.Issue root c.pool e σ) (sc : SCStep u e v)
    (wf : c.mem.WF) (eq : agrees u c.mem.heap) (ok : mapped c.mem.heap e) :
    ∃ d, site d = ⟨σ, c.known⟩ ∧ Turn root c (.mem e) ∅ d ∧ agrees v d.mem.heap ∧
      d.mem.heap.dom = c.mem.heap.dom ∧ SSA.Nom.supp (𝔸 := Nat) d.mem.heap ⊆ SSA.Nom.supp c.mem.heap := by
  cases h with
  | @read i a b κ here =>
    cases sc with
    | load _ _ _ load =>
      have bytes : u a = some b := by cases ha : u a <;> simp_all [readMem]
      have hb : c.mem.heap.val a = some (value b) := by simp [eq a, bytes]
      obtain ⟨U, msg⟩ := wf.value a _ hb
      let t := SSA.Pool.tid root i
      let m := c.mem.install (.inl t) (c.mem.view (.inl t) ⊔ U)
      let d : Source X := ⟨c.pool.setTree i (κ (value b)), m, c.known⟩
      have acc : Access c.mem t (SSA.Std.readA a) ∅ (value b) m :=
        .read ok (SSA.RAModelBridge.fits_le wf (wf.owner _) _) msg
      have st : SchedulerRA.turn root c (.load t a [b]) d := ⟨.read here, acc, rfl⟩
      refine ⟨d, rfl, ⟨.mem st.1, rfl, ⟨SchedulerRA.turn_step st, ?_⟩, st⟩, eq, rfl, by rfl⟩
      refine .base here ?_ (Finset.disjoint_empty_left _)
      refine ⟨_, (SSA.Std.mt_step .read a _).trans ((SSA.Std.step_read _ _).trans ?_),
        Set.mem_singleton _, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
      rw [hb]; rfl
  | @write i a b κ here =>
    cases sc
    change a ∈ c.mem.heap.dom at ok
    let t := SSA.Pool.tid root i
    let n := c.mem.clock.ts a + 1
    have later : c.mem.clock.ts a < n := Nat.lt_succ_self _
    have fresh : (c.mem.log a).msg n = none := by
      by_contra hn
      exact (Nat.not_le_of_gt later) ((wf.last a).2 n hn)
    let m := c.mem.write t a (value b) n
    let d : Source X := ⟨c.pool.setTree i (κ .unit), m, c.known⟩
    have upd : d.mem.heap = c.mem.heap.set a (value b) := by
      simp [d, m, SSA.RAModelBridge.Memory.write, later]
    have acc : Access c.mem t (SSA.Std.writeA a (value b)) ∅ .unit m :=
      .write ok (lt_of_le_of_lt (SSA.RAModelBridge.fits_le wf (wf.owner _) _) later) fresh
    have st : SchedulerRA.turn root c (.store t a [b]) d := ⟨.write here, acc, rfl⟩
    refine ⟨d, rfl, ⟨.mem st.1, rfl, ⟨SchedulerRA.turn_step st, ?_⟩, st⟩, ?_⟩
    · rw [upd]
      refine .base here ?_ (Finset.disjoint_empty_left _)
      exact ⟨_, (SSA.Std.mt_step .write (a, value b) _).trans
        ((SSA.Std.step_write _ _ _).trans (ite_eq_left ok)),
        Set.mem_singleton _, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
    · rw [upd]
      refine ⟨store_agrees eq a b, by simp [ok], ?_⟩
      simpa [value, SSA.Val.supp_num, SSA.Heap.dom_subset_supp _ ok] using
        SSA.Heap.supp_set_subset c.mem.heap a (value b)

end Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Proofs
