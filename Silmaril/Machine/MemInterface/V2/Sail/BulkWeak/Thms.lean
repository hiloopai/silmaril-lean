module

public import Silmaril.Machine.MemInterface.V2.Sail.BulkWeak.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.BulkWeak.Views
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.BulkWeak.Buffers

/-! # Guarded endpoint theorems for ordinary Sail requests -/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.BulkWeak

open Silmaril.X86.MemoryModel.Tso

variable {T : Type} {R : Region} {t : T} {c : Bulk.Call} {policy : T → Mem → Bulk.Policy}

theorem seen_initial (h : Mem) : Seen R t (RA.initial h) := fun _ _ => Nat.le_refl 0

theorem clear_initial (h : Mem) : Clear R t (xembed h) :=
  fun _ _ _ hw => (List.not_mem_nil hw).elim

variable [DecidableEq T]

/-- Every completed RA loop from a current view still knows the protected
bytes and agrees with the guarded bulk specification there. -/
theorem ra_returns {s u : RA.State T}
    (cover : Covers R c) (seen : Seen R t s)
    (guard : Bulk.Allowed (Bulk.SC.checked (policy t (RA.finalMem s)) (RA.finalMem s)) c)
    (run : RaRun R t c s u) :
    Seen R t u ∧ Returns R policy t c (RA.finalMem s) (RA.finalMem u) :=
  Proofs.ra_returns cover seen guard run

/-- The issuer sees the result even if its FIFO has not drained. -/
theorem tso_returns {s u : XState T}
    (cover : Covers R c) (clear : Clear R t s)
    (guard : Bulk.Allowed (Bulk.SC.checked (policy t (viewMem s t)) (viewMem s t)) c)
    (run : TsoRun R t c s u) :
    Clear R t u ∧ Returns R policy t c (viewMem s t) (viewMem u t) :=
  Proofs.tso_returns cover clear guard run

/-- Empty issuer endpoints suffice. Peers may still have disjoint pending writes. -/
theorem tso_drained {s u : XState T}
    (cover : Covers R c) (clear : Clear R t s)
    (guard : Bulk.Allowed (Bulk.SC.checked (policy t s.memory) s.memory) c)
    (start : s.buffer t = []) (stop : u.buffer t = []) (run : TsoRun R t c s u) :
    Clear R t u ∧ Returns R policy t c s.memory u.memory := by
  rw [← Proofs.drained start] at guard ⊢
  rw [← Proofs.drained stop]
  exact tso_returns cover clear guard run

/-- An actual MFENCE after the loop drains the issuer and publishes its result. -/
theorem tso_fenced {s u v : XState T}
    (cover : Covers R c) (clear : Clear R t s)
    (guard : Bulk.Allowed (Bulk.SC.checked (policy t (viewMem s t)) (viewMem s t)) c)
    (run : TsoRun R t c s u) (fence : Control.tso t (.barrier .mfence) () (.fence t) u v) :
    v.buffer t = [] ∧ Clear R t v ∧ Returns R policy t c (viewMem s t) v.memory :=
  Proofs.tso_fenced cover clear guard run fence

end Silmaril.Machine.MemInterface.V2.Sail.BulkWeak
