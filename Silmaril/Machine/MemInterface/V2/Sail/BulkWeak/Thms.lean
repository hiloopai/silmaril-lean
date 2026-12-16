module

public import Silmaril.Machine.MemInterface.V2.Sail.BulkWeak.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.BulkWeak.Views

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

end Silmaril.Machine.MemInterface.V2.Sail.BulkWeak
