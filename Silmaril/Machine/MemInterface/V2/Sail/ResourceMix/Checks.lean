module

import Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Thms
import Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Calloc.Thms
import Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Dialect.Thms
import Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Institution.Masks
import Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Outcome.Defs

/-! # Executable and kernel-checked resource schedules -/

namespace Silmaril.Machine.MemInterface.V2.Sail.ResourceMix

private def choose : Alloc.Choice := { layout := ⟨8, 4⟩ }
private def r : Alloc.Ref := { base := 8, generation := 0 }
private def allocated := (Alloc.run .sqlite Alloc.empty choose (.malloc64 2)).2
private def released := (Alloc.release allocated (some r)).2
private def reused := (Alloc.run .sqlite released choose (.malloc64 2)).2
private def initial := SQLiteMutex.initial (T := Nat)
private def held := (SQLiteMutex.Edit.acquire (s := initial) (t := 0) 0 .fixed rfl).apply
private def bound := (SQLiteMutex.Edit.create (s := held) (t := 0) true rfl).apply
private def retired := (SQLiteMutex.Edit.retire (s := bound) (t := 0) 12 true rfl).apply
private def guard := sqliteGuard (T := Nat) 0 [(12, r)]

-- Hold a separate static monitor while creating and retiring a dynamic mutex.
example : guard.owns 0 (held, ()) = true := rfl
example : guard.owns 1 (held, ()) = false := rfl
example : guard.activate allocated (held, ()) (bound, ()) := by decide
example : ¬ guard.activate Alloc.empty (held, ()) (bound, ()) := by decide
example : ¬ guard.commit (bound, ()) allocated.table released.table := by decide
example : guard.commit (retired, ()) allocated.table released.table := by decide
example : guard.openAccess (bound, ()) (.load (some r.borrow)) = false := rfl

private def probe (t : Nat) (s : Alloc.Heap) (l : SQLiteMutex.State Nat)
    (dst : Alloc.Ref) (op : Bulk.Op) (n : Nat) :=
  ((port guard ⟨some dst, some r⟩).loop t ⟨dst.address, op, n⟩ (s, l, ())).map Prod.fst

example : probe 0 allocated held r (.memset (-1)) 2 = some (.ok 8) := by decide
example : probe 1 allocated held r (.memset 0) 2 = none := by decide
example : probe 0 allocated bound r (.memset 0) 2 = some (.ub .destination) := by decide
example : probe 0 allocated held r.borrow (.memset 0) 1 = some (.ub .destination) := by decide
example : probe 0 reused held r (.memset 0) 0 = some (.ub .destination) := by decide
example : probe 0 reused held {r with generation := 1} (.memmove 8) 1 =
    some (.ub .source) := by decide
example : probe 0 allocated held (r.advance 1) (.memcpy 8) 2 = some (.ub .overlap) := by decide
example : probe 0 allocated held (r.advance 1) (.memmove 8) 2 = some (.ok 9) := by decide

private def array (t : Nat) (a : Alloc.ArraySize) (c : Alloc.Choice := choose) :=
  Calloc.lower (m := ⟨true, false, false⟩) rfl .sqlite guard t (Alloc.empty, held, ()) c a

private def bytes : Calloc.Result → Option (List (Option (BitVec 8)))
  | .done (.ok (some x), h) => some ((List.range 4).map (fun i => h.bytes (x.address + i)))
  | _ => none

example : bytes (array 0 (1, 2)) = some [some 0, some 0, none, none] := by decide
example : array 0 (0, 7) = .done (.ok none, Alloc.empty) := rfl
example : array 0 (1, 2) {} = .done (.ok none, Alloc.empty) := rfl
example : array 0 (0xffffffffffffffff, 2) = .done (.error .overflow, Alloc.empty) := rfl
example : array 1 (1, 2) = .blocked := rfl

-- Even a void request can trigger UB before a successful reply.
example : (Outcome.sqlite (.locking true)).offer 1 (.leave (some 0)) (allocated, held, ()) .ub :=
  ⟨true, rfl⟩
example : (Outcome.sqlite .omitted).offer 0 (.enter none) (allocated, held, ()) .error :=
  ⟨true, rfl⟩

-- The observed enter, malloc and memset compile to one typed SSA block.
private abbrev machine := realize.obj (withBulk .sqlite guard
  (SQLiteMutex.extra (.locking true) heapSync) .all)

private abbrev TraceLetter := Institution.WordLetter
  (Extension.sum (Extension.sum Alloc.memory Alloc.api) SQLiteMutex.api) Nat
  ((Alloc.Record Alloc.memory Nat ⊕ Alloc.Event Nat) ⊕ SQLiteMutex.Event Nat) .all

private def lockStep : TraceLetter :=
  .call 0 (.inl (.inr (.enter (some 0)))) ()
    (.inl (.inr ⟨0, .enter (some 0), (), some (.lock 0)⟩))

private def allocStep : TraceLetter :=
  .call 0 (.inl (.inl (.inr (.malloc64 2)))) (.ok (some r))
    (.inl (.inl (.inr (0, ⟨.malloc64 2, .ok (some r)⟩))))

private def cmd := Calloc.fill (m := .all) rfl r 2

private def fillStep : TraceLetter :=
  .call 0 (.inr cmd) (.ok 8) (.inr (cmd.1, 0, cmd.2.val, .ok 8))

private def painted : Alloc.Heap :=
  { allocated with bytes := Bulk.paint (.constant (some 0)) 8 0 2 allocated.bytes }

private theorem enter_ok : lockStep.step machine (Alloc.empty, initial, ()) (Alloc.empty, held, ()) :=
  ⟨⟨true, .acquire 0 .fixed rfl, rfl, rfl, rfl, rfl⟩, by decide⟩

private theorem malloc_ok : allocStep.step machine (Alloc.empty, held, ()) (allocated, held, ()) :=
  ⟨rfl, by decide, ⟨True.intro, rfl, choose, by decide, rfl, rfl⟩, rfl⟩

private theorem set_ok : fillStep.step machine (allocated, held, ()) (painted, held, ()) :=
  ⟨rfl, rfl⟩

example : Dialect.runs machine (Dialect.compile (Γ := []) [lockStep, allocStep, fillStep])
    PUnit.unit (Alloc.empty, initial, ()) (painted, held, ()) :=
  (Dialect.compile_iff ..).mpr ⟨_, enter_ok, _, malloc_ok, _, set_ok, rfl⟩

example : ¬ Dialect.runs machine (Dialect.compile (Γ := []) [allocStep])
    PUnit.unit (Alloc.empty, initial, ()) (allocated, initial, ()) := by
  intro h
  obtain ⟨_, step, _⟩ := (Dialect.compile_iff ..).mp h
  exact Bool.noConfusion step.1

end Silmaril.Machine.MemInterface.V2.Sail.ResourceMix
