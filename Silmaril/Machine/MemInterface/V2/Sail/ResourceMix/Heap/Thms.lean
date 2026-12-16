module

public import Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Heap.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Institution.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.Alloc.Thms
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.ResourceMix.Heap

/-! # Ownership, retirement, and coherent bulk restriction -/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ResourceMix

open CategoryTheory
open Alloc (Heap Ref)
open Institution

variable {B : Interface.{0, 0}} {T G L : Type} {p : Alloc.Policy} {g : Guard T L}
    {locks : Control.Handler B T G (Heap × L)} {m : Bulk.Mask} {s u : Heap × L}

theorem mutex_keeps [DecidableEq T] : KeepsHeap (Mutex.extra (T := T) heapSync) :=
  fun h => h.2.2

theorem sqlite_keeps [DecidableEq T] (mode : SQLiteMutex.Mode) :
    KeepsHeap (SQLiteMutex.extra (T := T) mode heapSync) :=
  Proofs.sqlite_keeps mode

/-- Validity and permanent retirement survive arbitrary interleavings. -/
theorem path_safe (keeps : KeepsHeap locks) {w}
    (h : path (realize.obj (withBulk p g locks m)) w s u) : g.Safe s u :=
  Proofs.path_safe keeps h

theorem pin_live {x : Ref} (hb : g.Backed s) (hx : x ∈ g.pins s.2) :
    ∃ b ∈ s.1.table.live, b.generation = x.generation :=
  Proofs.pin_live hb hx

/-- No holder of a different alias can successfully free the pinned block. -/
theorem no_free {t e} {x y : Ref} (v : s.1.table.Valid) (hb : g.Backed s)
    (pin : x ∈ g.pins s.2) (same : y.generation = x.generation) :
    ¬ (protectedHeap p g locks).left t (.free (some y)) (.ok ()) e s u :=
  Proofs.no_free v hb pin same

theorem bulk_frame {t c r e} (h : bulkHandler m g t c r e s u) :
    u.1.table = s.1.table ∧ u.2 = s.2 :=
  Proofs.bulk_frame h

theorem bulk_owned {t c dst e} (h : bulkHandler m g t c (.ok dst) e s u) :
    g.owns t s.2 = true := by
  have gate := ((Bulk.spec_ok ..).mp h.2).1.access
  by_contra closed
  simp [port, closed] at gate

theorem stale_span (r : Ref) (mode : Alloc.Mode) (a n : Nat)
    (dead : s.1.table.Dead r.generation) : span g s mode (some r) a n = false := by
  simp [span, Alloc.dead_check _ _ _ _ dead, Except.isOk, Except.toBool]

theorem raw_locks [DecidableEq T] (k : Nat) (ticket : T → V2.X86.x86Interface.Cmd → Ref) :
    keepRight.obj (raw p k ticket) = Alloc.protectedSC k ticket := rfl

theorem raw_alloc [DecidableEq T] (k : Nat) (ticket : T → V2.X86.x86Interface.Cmd → Ref) :
    layer.obj (swap.obj (raw p k ticket)) = Alloc.lockedSC p k ticket := rfl

variable {I : Interface.{0, 0}} {E : Type} {a b c : Bulk.Mask}

theorem narrow_id (h : a ≤ a) :
    narrow h = 𝟭 (Extension.Extended I (bulkAPI a) T E (bulkEvent T)) := rfl

theorem narrow_comp (f : a ≤ b) (j : b ≤ c) (h : a ≤ c) :
    narrow (I := I) (T := T) (E := E) j ⋙ narrow f = narrow h := rfl

theorem narrow_forget (h : a ≤ b) :
    narrow h ⋙ Extension.forget I (bulkAPI a) T E (bulkEvent T) =
      Extension.forget I (bulkAPI b) T E (bulkEvent T) := rfl

theorem narrow_heap (h : a ≤ b) :
    (narrow h).obj (withBulk p g locks b) = withBulk p g locks a := rfl

end Silmaril.Machine.MemInterface.V2.Sail.ResourceMix
