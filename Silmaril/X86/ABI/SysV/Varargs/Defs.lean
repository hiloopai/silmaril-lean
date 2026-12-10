module

public import Silmaril.X86.ABI.SysV.Call.Defs

/-! System V AMD64 variable argument lists. The type index describes the
remaining promoted actuals. It occupies no space in the LP64 va_list. -/

@[expose] public section
namespace Silmaril.X86.ABI.SysV

open Silmaril.Machine.SystemV.Abi

def vaListType : Ty := .array (.struct
  [.scalar (.integer .int .unsigned), .scalar (.integer .int .unsigned), .pointer, .pointer]) 1

def Cursor.va (c : Cursor) (save : Nat) : VaList :=
  ⟨8 * c.gp, 48 + 16 * c.fp, c.overflow, save⟩

/-- Translate the psABI byte offsets back to bank indices for the shared
chunker. The decision and advancement are made by VaList.next. -/
def vaStep (v : VaList) (o : Object) : Allocation × VaList :=
  let (source, next) := v.next o
  let place := match source with
    | .stack address => Place.stack address
    | .registers gp fp => .registers (gp / 8) ((fp - 48) / 16)
  (⟨o, place⟩, next)

def vaWalk (v : VaList) : List Object → List Allocation × VaList
  | [] => ([], v)
  | o :: rest =>
      let first := vaStep v o
      let tail := vaWalk first.2 rest
      (first.1 :: tail.1, tail.2)

/-- Saved GP slots are 8 bytes, XMM slots 16 bytes. SSEUP refers to a
subrange of the same slot. There is no save slot for ST or YMM/ZMM tails. -/
def Range.saveAddress (r : Range) (save : Nat) : Option Nat :=
  match r.source with
  | .memory address => some address
  | .register (.gp reg) =>
      let i := gpArguments.idxOf reg
      if i < 6 && r.bytes ≤ 8 then some (save + 8 * i) else none
  | .register (.vector i offset) =>
      if i < 8 && offset + r.bytes ≤ 16 then some (save + 48 + 16 * i + offset) else none
  | .register (.x87 _) => none

def Range.saved (r : Range) (save : Nat) : Option Range := do
  let address ← r.saveAddress save
  guard (address + r.bytes ≤ 2 ^ 64)
  return { r with source := .memory address }

def Allocation.savedRanges (a : Allocation) (save : Nat) : Option (List Range) := do
  (← a.ranges.toOption).mapM (·.saved save)

/-- Candidate prologue saves when the callee knows only its named prefix
and the AL upper bound. Each pair is a register read and a memory write.
Slots provably unused by the callee may be omitted. -/
def Cursor.saveRanges (c : Cursor) (al save : Nat) : Option (List (Range × Range)) := do
  guard (c.valid ∧ c.fp ≤ al ∧ al ≤ 8)
  let gp := (gpArguments.drop c.gp).map fun reg => Range.mk 0 8 (.register (.gp reg))
  let fp := ((List.range al).drop c.fp).map fun i => Range.mk 0 16 (.register (.vector i 0))
  (gp ++ fp).mapM fun r => do return (r, ← r.saved save)

def savedReader (read : Reader) (save : Nat) : Reader :=
  fun r => (r.saved save).bind read

/-- Sufficient prologue condition. Only the slices actually requested need
to agree, including the stack arguments still live when va_arg reads them. -/
def SavedFor (before after : Reader) (save : Nat) (args : List Allocation) : Prop :=
  ∀ a ∈ args, ∀ ranges, a.ranges = .ok ranges →
    ∀ r ∈ ranges, savedReader after save r = before r

/-- The LP64 representation of the four fields, little endian. -/
def vaRecord (v : VaList) : List UInt8 :=
  Ffi.bytesOfNat v.gpOffset 0 4 ++ Ffi.bytesOfNat v.fpOffset 0 4 ++
    Ffi.bytesOfNat v.overflowArgArea 0 8 ++ Ffi.bytesOfNat v.regSaveArea 0 8

def VaRepresentable (v : VaList) : Prop :=
  v.valid ∧ v.overflowArgArea < 2 ^ 64 ∧ v.regSaveArea < 2 ^ 64

instance (v : VaList) : Decidable (VaRepresentable v) :=
  by unfold VaRepresentable VaList.valid; infer_instance

def VaStored (state : Ffi.State) (address : Nat) (v : VaList) : Prop :=
  VaRepresentable v ∧ address % 8 = 0 ∧ Ffi.StoredAt state address (vaRecord v)

/-- va_list[1] has two 32-bit offsets followed by two 64-bit pointers. -/
def vaRecordRange (address : Nat) : Range := ⟨0, 24, .memory address⟩

def vaLoad (s : Ffi.State) (address : Nat) : Option VaList := do
  guard (address % 8 = 0)
  let raw ← readMemory s address 24
  let v : VaList := ⟨raw % 2 ^ 32, (raw >>> 32) % 2 ^ 32,
    (raw >>> 64) % 2 ^ 64, raw >>> 128⟩
  guard (VaRepresentable v)
  return v

def vaStore (s : Ffi.State) (address : Nat) (v : VaList) : Option Ffi.State := do
  guard (VaRepresentable v ∧ address % 8 = 0 ∧ address + 24 ≤ 2 ^ 64)
  let bytes := (vaRecord v).map fun b => BitVec.ofNat 8 b.toNat
  let memory ← s.machine.memory.writeBytes address bytes
  return { s with machine := { s.machine with memory } }

/-- A dead handle has no usable cursor. Copying duplicates the cursor, while
both handles refer to the same underlying save/overflow areas. -/
structure VaHandle (remaining : List Ty) where
  profile : Profile
  live : Option VaList
  deriving Repr

def vaStart (s : Signature) (base save : Nat) : Option (VaHandle s.mode.extras) := do
  let p ← (s.plan base).toOption
  guard p.variadic
  let v := p.start.va save
  guard (VaRepresentable v)
  return ⟨s.profile, some v⟩

def vaCopy {ts : List Ty} (h : VaHandle ts) : Option (VaHandle ts) :=
  h.live.map (fun _ => h)

def vaEnd {ts : List Ty} (h : VaHandle ts) : VaHandle ts := { h with live := none }

/-- Range query and cursor update without fetching an object. -/
def vaLocate {t : Ty} {ts : List Ty} (h : VaHandle (t :: ts)) :
    Option (Allocation × VaHandle ts) := do
  let v ← h.live
  guard (VaRepresentable v)
  let object ← (t.extraObject h.profile).toOption
  let (a, next) := vaStep v object
  guard (VaRepresentable next)
  return (a, ⟨h.profile, some next⟩)

def vaRanges {t : Ty} {ts : List Ty} (h : VaHandle (t :: ts)) : Option (List Range) := do
  let v ← h.live
  (← vaLocate h).1.savedRanges v.regSaveArea

/-- Reconstruct in object order; adjacent eightbytes can come from unrelated
GP and XMM slots. No alignment of a temporary host object is assumed. -/
def vaArg {t : Ty} {ts : List Ty} (h : VaHandle (t :: ts)) (read : Reader)
    (tags : t.shape.Tags) : Option (t.Value × VaHandle ts) := do
  let v ← h.live
  let (a, next) ← vaLocate h
  let image ← a.image (savedReader read v.regSaveArea)
  let value ← t.shape.decode tags image
  return (value, next)

/-- Relational va_arg permits any union arm consistent with the observed bits. -/
def VaArgAt {t : Ty} {ts : List Ty} (h : VaHandle (t :: ts)) (read : Reader)
    (value : t.Value) (next : VaHandle ts) : Prop :=
  ∃ v a, h.live = some v ∧ vaLocate h = some (a, next) ∧
    Encodes t value (a.image (savedReader read v.regSaveArea))

/-- Traverse every remaining promoted actual, ending at the supplied cursor. -/
def VaArgsAt (read : Reader) (finish : VaList) :
    (ts : List Ty) → Values ts → VaHandle ts → Prop
  | [], _, h => h.live = some finish
  | _ :: ts, (value, vs), h => ∃ next, VaArgAt h read value next ∧ VaArgsAt read finish ts vs next

/-- Executable traversal with one application-provided union selector per
value. Non-union leaves use the unique unit selector. -/
def vaReadAll (read : Reader) : (ts : List Ty) → Tags ts → VaHandle ts →
    Option (Values ts × VaList)
  | [], _, h => h.live.map fun v => ((), v)
  | _ :: ts, (tag, tags), h => do
      let (v, next) ← vaArg h read tag
      let (vs, finish) ← vaReadAll read ts tags next
      return ((v, vs), finish)

end Silmaril.X86.ABI.SysV
