module

import Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Workers.Thms

/-! Public clients with a live neighboring allocation and already spent generations. -/

open Silmaril.Machine.MemInterface.V2.Sail
open LifetimeOwnership RaceUB Silmaril.X86.MemoryModel.Tso

noncomputable section

private def frame : SSA.Heap Nat := SSA.Heap.single 9 (.num 42)
private def backing : Alloc.Heap := ⟨SchedulerRA.single 9 42, ⟨[(Cell.mk 9 3).block], 7⟩⟩

private theorem bytes : SchedulerRA.agrees backing.bytes frame := by
  intro x
  by_cases h : x = 9 <;> simp [frame, backing, SSA.Heap.single_val, SchedulerRA.single, SchedulerRA.value, h]

private theorem compatible : Handoff.Compatible frame backing 8 := by
  refine ⟨bytes, ?_, ?_, by decide⟩
  · simp [backing, Alloc.Table.Valid, Alloc.Layout.fits, Cell.block]
  · simp [frame, SSA.Heap.supp_single, SSA.Val.supp_num]

example : ∃ j B d, Path 0 (Handoff.initial frame) backing (Handoff.word ⟨8, 7⟩ j) B d
    (Handoff.result backing) ∧ d.mem.heap = frame ∧ d.pool.Done (.num 1) := by
  obtain ⟨j, _, B, d, _, _, _, _, path, frameEq, done, _⟩ := Handoff.runs compatible
  exact ⟨j, B, d, path, frameEq, done⟩

example : (Handoff.result backing).check (Cell.mk 8 7).ticket .read 1 = .error (.ub .stale) :=
  Alloc.dead_check _ _ _ _ (Handoff.retired compatible.valid)

example : ∃ k, Calls (Handoff.result backing) (.alloc 0 ⟨8, 8⟩ 99) k ∧
    Calls k (.read 0 ⟨8, 8⟩ 99) k ∧ k.check (Cell.mk 8 7).ticket .read 1 = .error (.ub .stale) :=
  Handoff.reuse compatible 99

example (p : Policy) :
    ¬ Fault (schedule 0) Event.action p Buffered (Handoff.entry frame backing) (xembed backing.bytes) := by
  obtain ⟨_, inv⟩ := Handoff.ownership bytes
  exact (no_fault inv p).2.2

example {g : SSA.Heap Nat} {h : Alloc.Heap} {a : Nat} (ok : Handoff.Compatible g h a) :
    ∃ B, (SSA.Std.model Nat).Mt.withSched.Exits (SSA.run (Handoff.initial g).pool) g B (.num 1) g := by
  obtain ⟨_, _, B, _, _, _, _, _, _, _, _, exit⟩ := Handoff.runs ok
  exact ⟨B, exit⟩

private theorem neighbor : Handoff.Compatible frame backing 10 :=
  ⟨bytes, compatible.valid, by simp [frame, SSA.Heap.supp_single, SSA.Val.supp_num], by decide⟩

example : ∃ i j B d, Path 0 (Workers.initial frame) backing (Workers.word 8 10 7 i j) B d
    (Handoff.result (Handoff.result backing)) ∧ d.mem.heap = frame ∧ d.pool.Done (.num 1) := by
  obtain ⟨i, j, _, _, B, d, _, _, _, _, path, eq, done, _⟩ := Workers.runs compatible neighbor (by decide)
  exact ⟨i, j, B, d, path, eq, done⟩

example : (Handoff.result (Handoff.result backing)).table.next = 9 := rfl

example {i j : Nat} {z : Cut (SSA.Val Nat)}
    (go : Execution (Offer 0) (Workers.entry frame backing) (Workers.word 8 10 7 i j) z) :
    [i, 8, 10, j].Nodup :=
  (fresh_binders go).1

example {i j : Nat} {z : Cut (SSA.Val Nat)} :
    ¬ Execution (Offer 0) (Workers.entry frame backing) (Workers.word 8 8 7 i j) z := by
  intro go
  have dis : [i, 8, 8, j].Nodup := (fresh_binders go).1
  simp at dis

example {X : Type} [SSA.Nom.Nominal Nat X] {root : Nat} {q z : Cut X} {m n : Mem}
    {es : List LifetimeOwnership.Event} {o : MixedScheduler.Rights}
    (inv : RangeOwnership.At root q.site (q.ledger.heap m).bytes o)
    (path : Execution (Offer root) q es z) :
    Execution Buffered (xembed m) es (xembed n) ↔
      ∃ s, Execution Protocol.RAStep (Protocol.RAState.embed (RA.initial m))
        (es.map Event.action) s ∧ RA.finalMem s.bytes = n :=
  (tso_iff_sc inv path).trans (ra_iff_sc inv path).symm

end
