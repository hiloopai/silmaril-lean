module

public import Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.Alloc.Models.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.SQLiteMutex.Models
public import Silmaril.Machine.MemInterface.V2.Sail.Bulk.Thms

/-! # Checked SC heaps, opaque mutexes and optional reserved allocation lifetimes -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ResourceMix

open CategoryTheory
open Alloc (Heap Ref Ptr)
open Silmaril.X86.MemoryModel.Tso (Byte)

variable {I B : Interface.{0, 0}} {T E G L : Type}

/-- All ordinary accesses, allocations and bulk calls obey the same exclusion policy.
A pin reserves a whole allocation, including aliases with different offsets or rights. -/
structure Guard (T L : Type) where
  owns : T → L → Bool
  pins : L → List Ref

def Guard.reserved (g : Guard T L) (l : L) (r : Ref) : Bool :=
  (g.pins l).any fun b => b.base == r.base && b.generation == r.generation

def Guard.openAccess (g : Guard T L) (l : L) : Alloc.Access → Bool
  | .load p | .store p _ => !(p.any (g.reserved l))

/-- Test the proposed edit, so even a resize of pinned storage may fail normally. -/
def Guard.commit (g : Guard T L) (l : L) (before after : Alloc.Table) : Prop :=
  ∀ r ∈ g.pins l, before.lookup r = after.lookup r
  deriving Decidable

/-- Creating a new binding requires a live, writable byte. -/
def Guard.activate (g : Guard T L) (h : Heap) (l l' : L) : Prop :=
  ∀ r ∈ g.pins l', r ∈ g.pins l ∨ (h.check r .write 1).isOk
  deriving Decidable

abbrev Checked (B : Interface.{0, 0}) (T G : Type) :=
  Model Alloc.memory Alloc.api B T (Alloc.Record Alloc.memory T) (Alloc.Event T) G

/-- Successful lock edges preserve the SC heap. No publication queue is hidden. -/
def heapSync : Mutex.Visibility T Heap Unit := fun _ _ s _ u _ => u = s

/-- A closed client guard means no transition. Allocation and access faults
retain their typed markers. SQLite's separate diagnostics come from its interpreter. -/
abbrev protectedHeap (p : Alloc.Policy) (g : Guard T L)
    (locks : Control.Handler B T G (Heap × L)) : Checked B T G where
  base := {
    State := Heap × L
    handle t c r e s u := g.owns t s.2 ∧ g.openAccess s.2 c ∧
      (Alloc.checked p.unwritten T).handle t c r e s.1 u.1 ∧ s.2 = u.2
    env _ _ := False }
  left t c r e s u := g.owns t s.2 ∧ g.commit s.2 s.1.table u.1.table ∧
    liftLeft (Alloc.heapModel p T).extra t c r e s u
  right t c r e s u := locks t c r e s u ∧ g.activate s.1 s.2 u.2

/-- Drop the lock frame on the guarded memory/allocator fragment. -/
def toAllocator (p : Alloc.Policy) (g : Guard T L) (locks : Control.Handler B T G (Heap × L)) :
    keepLeft.obj (protectedHeap p g locks) ⟶ Alloc.heapModel p T :=
  ⟨⟨Prod.fst, fun h => h.2.2.1, fun h => h.elim⟩, fun h => h.2.2.1⟩

/-- Drop client restrictions, retaining the entire ownership and visibility protocol. -/
def toLocks (p : Alloc.Policy) (g : Guard T L) (locks : Control.Handler B T G (Heap × L)) :
    keepRight.obj (protectedHeap p g locks) ⟶
      (⟨Extension.frame (Alloc.checked p.unwritten T) L, locks⟩ :
        Extension.Extended Alloc.memory B T (Alloc.Record Alloc.memory T) G) :=
  ⟨⟨id, fun h => h.2.2, fun h => h.elim⟩, fun h => h.1⟩

def mutexGuard [DecidableEq T] (k : Nat) : Guard T (Mutex.Locks T Unit) :=
  ⟨fun t s => decide (s.owner k = some t), fun _ => []⟩

abbrev generic [DecidableEq T] (k : Nat) :=
  protectedHeap Alloc.Policy.generic (mutexGuard (T := T) k) (Mutex.extra heapSync)

/-- Dynamic pins persist through leave, including the last recursive leave.
Only mutex retirement disables a live binding. -/
def liveSlot : SQLiteMutex.Slot T → Bool
  | .idle _ | .held .. => true
  | _ => false

def sqliteGuard [DecidableEq T] (k : Nat) (bindings : List (Nat × Ref) := []) :
    Guard T (SQLiteMutex.State T × Unit) :=
  ⟨fun t s => decide (s.1.owners k = some t),
    fun s => (bindings.filter (fun b => liveSlot (s.1.slot b.1))).map Prod.snd⟩

abbrev sqlite [DecidableEq T] (k : Nat) (bindings : List (Nat × Ref) := [])
    (supportsTry : Bool := true) :=
  protectedHeap Alloc.Policy.sqlite (sqliteGuard (T := T) k bindings)
    (SQLiteMutex.extra (.locking supportsTry) heapSync)

/-- Reuse the raw x86 Sail SC adapter when command-level provenance is supplied. -/
abbrev raw [DecidableEq T] (p : Alloc.Policy) (k : Nat)
    (ticket : T → V2.X86.x86Interface.Cmd → Ref) :=
  Model.mk (Alloc.protectedSC k ticket).base (Alloc.lockedSC p k ticket).extra
    (Alloc.protectedSC k ticket).extra

/-! ## Bulk on a checked heap -/

/-- Tickets come from the caller. Never reconstruct a reference by searching
for the current occupant of a numeric address. -/
structure Tickets where
  dst : Ptr
  src : Ptr := none
  deriving DecidableEq, Repr

def span (g : Guard T L) (s : Heap × L) (mode : Alloc.Mode) (p : Ptr) (a n : Nat) : Bool :=
  p.any fun r => r.address == a && !g.reserved s.2 r && (s.1.check r mode n).isOk

/-- Copying carries the optional byte unchanged. Filling initializes it.
The SC guard excludes competing clients for the duration of the call. -/
def port (g : Guard T L) (refs : Tickets) : Bulk.Port T (Heap × L) (Option Byte) where
  view s := s.1.bytes
  replace s m := ({ s.1 with bytes := m }, s.2)
  readback _ _ := rfl
  unchanged _ := rfl
  overwrite _ _ _ := rfl
  fresh := some
  policy t s := {
    limit := 2^64
    readable := span g s .read refs.src
    writable := span g s .write refs.dst
    access _ _ _ := if g.owns t s.2 then .isolated else .blocked }

/-- Every invocation carries its own provenance, even on same-address reuse. -/
abbrev bulkAPI (m : Bulk.Mask) : Interface :=
  ⟨Tickets × (Bulk.api m).Cmd, fun _ => Bulk.Outcome⟩

abbrev bulkEvent (T : Type) := Tickets × Bulk.Event T

def bulkHandler (m : Bulk.Mask) (g : Guard T L) :
    Control.Handler (bulkAPI m) T (bulkEvent T) (Heap × L) :=
  fun t c r e s u => e = (c.1, t, c.2.val, r) ∧ (port g c.1).spec t c.2.val s = some (r, u)

/-- Add bulk after the first API. Keeping the right handler here drops the
second API and retains bulk. Apply to `swap.obj X` for the other projection. -/
abbrev stack {A : Interface.{0, 0}} {F : Type} (X : Model I A B T E F G)
    (m : Bulk.Mask) (h : Control.Handler (bulkAPI m) T (bulkEvent T) X.base.State) :
    Model (Extension.sum I A) B (bulkAPI m) T (E ⊕ F) G (bulkEvent T) :=
  ⟨realize.obj (keepLeft.obj X), X.right, h⟩

abbrev withBulk (p : Alloc.Policy) (g : Guard T L)
    (locks : Control.Handler B T G (Heap × L)) (m : Bulk.Mask) :=
  layer.obj (stack (protectedHeap p g locks) m (bulkHandler m g))

/-- All pinned references designate live, writable storage. -/
def Guard.Backed (g : Guard T L) (s : Heap × L) : Prop :=
  ∀ r ∈ g.pins s.2, (s.1.check r .write 1).isOk

/-- Invariants propagated by a trace, including permanence of prior retirements. -/
def Guard.Safe (g : Guard T L) (s u : Heap × L) : Prop :=
  s.1.table.SafeAfter u.1.table ∧ (g.Backed s → g.Backed u)

def KeepsHeap (locks : Control.Handler B T G (Heap × L)) : Prop :=
  ∀ {t c r e s u}, locks t c r e s u → u.1 = s.1

def narrow {a b : Bulk.Mask} (h : a ≤ b) :
    Extension.Extended I (bulkAPI b) T E (bulkEvent T) ⥤
    Extension.Extended I (bulkAPI a) T E (bulkEvent T) where
  obj X := ⟨X.base, fun t c => X.extra t (c.1, (Bulk.widen h).cmdMap c.2)⟩
  map f := ⟨f.base, fun hh => f.extra hh⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end Silmaril.Machine.MemInterface.V2.Sail.ResourceMix
