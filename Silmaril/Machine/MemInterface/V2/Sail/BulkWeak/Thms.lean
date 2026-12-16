module

public import Silmaril.Machine.MemInterface.V2.Sail.BulkWeak.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.BulkWeak.Views
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.BulkWeak.Buffers
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.BulkWeak.Realize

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

/-- The SC execution embeds with empty FIFOs. -/
theorem of_sc {h u : Mem} (sc : Bulk.SC.execution t c h u) :
    TsoRun R t c (xembed h) (xembed u) :=
  Proofs.of_sc sc

/-- Transport an initially empty, finally drained TSO loop, including
disjoint peer steps. The full endpoint agrees in this simulation. -/
theorem of_tso {h : Mem} {u : XState T} (run : TsoRun R t c (xembed h) u)
    (empty : ∀ j, u.buffer j = []) :
    ∃ r, RaRun R t c (RA.initial h) r ∧ RA.finalMem r = u.memory :=
  Proofs.of_tso run empty

/-- Every successful abstract call has a concrete execution on both machines. -/
theorem realize {h u : Mem} (ok : (Bulk.SC.port policy).spec t c h = some (.ok c.dst, u)) :
    TsoRun R t c (xembed h) (xembed u) ∧
      ∃ r, RaRun R t c (RA.initial h) r ∧ RA.finalMem r = u := by
  have guard := ((Bulk.spec_ok ..).mp ok).1
  have tso := of_sc (R := R) ((Bulk.SC.execution_iff policy t c h u guard).mpr ok)
  exact ⟨tso, of_tso tso (fun _ => rfl)⟩

/-- Acquiring a mutex that has published the latest stamps supplies the entry guard. -/
theorem ra_acquire {k : Nat} {z y : RA.State T × Mutex.Locks T Mutex.Views}
    (lock : Mutex.ra.extra t (.lock k) () (t, .lock k) z y)
    (pub : ∀ x, R x → z.1.latest x ≤ z.2.published k x) :
    Seen R t y.1 :=
  Proofs.acquire lock pub

/-- Releasing the mutex publishes the current stamps needed by a later acquirer. -/
theorem ra_release {k : Nat} {z y : RA.State T × Mutex.Locks T Mutex.Views}
    (unlock : Mutex.ra.extra t (.unlock k) () (t, .unlock k) z y)
    (current : Seen R t z.1) :
    ∀ x, R x → y.1.latest x ≤ y.2.published k x :=
  Proofs.release unlock current

end Silmaril.Machine.MemInterface.V2.Sail.BulkWeak
