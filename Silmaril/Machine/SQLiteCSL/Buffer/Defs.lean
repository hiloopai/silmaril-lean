module

public import Silmaril.Machine.SQLiteCSL.Mutex.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.Alloc.Thms

/-! # A mutex-protected SQLite buffer with a staged realloc reply -/

@[expose] public section
namespace Silmaril.Machine.SQLiteCSL.Buffer

open Silmaril.Logic.Separation.FirstOrder
open Silmaril.SSA.SeparationInstitution (Process)
open Silmaril.Machine.MemInterface.V2.Sail

/-- The handle kept by the client and the most recent returned pointer
can differ after a failed growth. -/
structure Box where
  heap : Alloc.Heap
  ptr : Alloc.Ptr
  reply : Alloc.Ptr

def Box.ready (b : Box) : Prop :=
  b.heap.table.Valid ∧ ∀ r, b.ptr = some r → ∃ a, b.heap.check r .release 0 = .ok a

abbrev R := resource Box

/-- One slot owns a whole allocator arena and its client registers. -/
def owns (i : Nat) (P : Box → Prop) : Set R.carrier :=
  {w | ∃ b, P b ∧ w = singleton i b}

abbrev Action (C : Type) := SQLiteMutex.State Nat → Box → C → Option Box

/-- Enforce the selected mutex. A missing reply from any choice is a fault.
The edit to the logical store leaves every other arena unchanged. -/
def applyAt {C : Type} (key t i : Nat) (op : Action C) : Process R (SQLiteMutex.State Nat) Unit :=
  .atomic (fun s w => s.owners key ≠ some t ∨ w i = none ∨
    ∃ b c, w i = some b ∧ op s b c = none)
    (fun s w u v => u = s ∧ s.owners key = some t ∧
      ∃ b c b', w i = some b ∧ op s b c = some b' ∧ v = Function.update w i (some b'))

/-- Save the old pointer on positive-size OOM. A zero request frees it. -/
def stage (n : Nat) (b : Box) (r : Alloc.Ptr) (h : Alloc.Heap) : Box :=
  ⟨h, if n = 0 then none else r.or b.ptr, r⟩

def resize (n : BitVec 64) : Action Alloc.Choice := fun _ b c =>
  let z := Alloc.run .sqlite b.heap c (.realloc64 b.ptr n)
  z.1.toOption.map fun r => stage n.toNat b r z.2

def release : Action Unit := fun _ b _ =>
  let z := Alloc.release b.heap b.ptr
  z.1.toOption.map fun _ => ⟨z.2, none, none⟩

/-- Successful growth preserves the prefix of the original allocation,
even on same-address reuse. Every old generation is then retired. -/
def Resized (n : Nat) (b u : Box) : Prop :=
  u.ready ∧ b.heap.table.SafeAfter u.heap.table ∧
  match u.reply with
  | none => if n = 0 then u.ptr = none ∧
      (∀ r, b.ptr = some r → u.heap.table.Dead r.generation)
    else u.heap = b.heap ∧ u.ptr = b.ptr
  | some r => u.ptr = some r ∧ 0 < n ∧ 8 ∣ r.address ∧
      (∃ a, u.heap.check r .write n = .ok a) ∧
      ∀ x old, b.ptr = some x → b.heap.check x .release 0 = .ok old →
        u.heap.table.Dead x.generation ∧
        ∀ j < min n old.capacity, u.heap.bytes (r.address+j) = b.heap.bytes (x.address+j)

namespace Institution

open Silmaril.SSA.SeparationInstitution

abbrev vocabulary : Vocabulary := ⟨SQLiteMutex.State Nat, Unit, Empty, Unit⟩

def semantics : Semantics vocabulary :=
  processSemantics vocabulary (fun _ => Empty.elim) (fun _ _ => Process.forkJoin)

abbrev signature : Silmaril.SSA.SeparationInstitution.Signature vocabulary := ⟨⟨Set R.carrier⟩, Bool⟩

def model (n : BitVec 64) (l : SQLiteCSL.Mutex.Lock Box) (t u i : Nat) :
    Model semantics signature :=
  ⟨R, id, fun grow => if grow then SQLiteCSL.Mutex.critical l t (applyAt l.key t i (resize n))
    else SQLiteCSL.Mutex.critical l u (applyAt l.key u i release)⟩

def contract (l : SQLiteCSL.Mutex.Lock Box) (t u i : Nat) : Sentence signature :=
  let p : Formula signature := .sep (.atom (SQLiteCSL.Mutex.ticket l t 0)) (.atom (SQLiteCSL.Mutex.ticket l u 0))
  .triple (fun s => .atom (SQLiteCSL.Mutex.bank l (owns i Box.ready) s))
    p (.app () (.name true) (.name false)) (fun _ => p)

end Institution
end Silmaril.Machine.SQLiteCSL.Buffer
