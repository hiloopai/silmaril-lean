module

public import Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Workers.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.LifetimeOwnership.WorkerRun

/-! # Two interior lifetimes in a single execution of a typed region -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Workers

open _root_.SSA Ref Std
open Silmaril.X86.MemoryModel.Tso RaceUB
open scoped ProdAlg
variable {g : Heap Nat} {h : Alloc.Heap} {a b : Nat}

/-- The original CSL postcondition still holds, in both modes. -/
theorem derived (μ : Mode) :
    CDerOn (specs Nat) (eff Nat) (ax Nat) CRule.NoEqEffect (.reg μ
      (.arr (Ty.base SBase.val) ((Ref.obsA (thr Nat) _ ⊤ ∅).star post1) Fx.one)
      program (Ref.obsA (thr Nat) [] ⊤ ∅) effect) :=
  Proofs.derived μ

theorem certified (g : Heap Nat) : RAModelBridge.Certified 0 (initial g) :=
  Proofs.certified g

/-- All offers of the typed program are race-free, for any represented frame. -/
theorem drf (eq : SchedulerRA.agrees h.bytes g) (p : Policy) :
    ¬ Fault (schedule 0) Event.action p Calls (entry g h) h ∧
    ¬ Fault (schedule 0) Event.action p raStep (entry g h) (Protocol.RAState.embed (RA.initial h.bytes)) ∧
    ¬ Fault (schedule 0) Event.action p Buffered (entry g h) (xembed h.bytes) := by
  have e : (entry g h).ledger.heap h.bytes = h := LifetimeOwnership.Proofs.empty_mask h
  simpa only [e] using program_drf (q := entry g h) (m := h.bytes) (certified g) rfl (by rw [e]; exact eq) p

/-- A child allocates between spawn and join. The parent then allocates a
second byte, recovers it from another child at join and reads and frees it.
The frame survives and the allocator spends exactly two generations. -/
theorem runs (ok : Handoff.Compatible g h a) (next : Handoff.Compatible g h b) (ne : a ≠ b) :
    ∃ i j z s B d, let es := word a b h.table.next i j
      Execution (Offer 0) (entry g h) es z ∧
      Execution Protocol.RAStep (Protocol.RAState.embed (RA.initial h.bytes)) (es.map Event.action) s ∧
      Execution Buffered (xembed h.bytes) es (xembed (RA.finalMem s.bytes)) ∧
      z.ledger.heap (RA.finalMem s.bytes) = Handoff.result (Handoff.result h) ∧
      Path 0 (initial g) h es B d (Handoff.result (Handoff.result h)) ∧
      d.mem.heap = g ∧ d.pool.Done (.num 1) ∧
      (Std.model Nat).Mt.withSched.Exits (SSA.run (initial g).pool) g B (.num 1) g :=
  Proofs.runs ok next ne

end Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Workers
