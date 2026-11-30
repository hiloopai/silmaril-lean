module

public import Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Defs
public import Silmaril.Formats.ELF.Link.Defs

@[expose] public section

namespace Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Call

open Silmaril.Formats.ELF (Bytes ObjectFile ObjectRelocation readObject)
open Silmaril.Formats.ELF.Link (applyPatch)
open Silmaril.Machine.Region (Mapping)
open Silmaril.Semantics.FunctionBag
open Silmaril.X86 (MState Word Byte)
open Silmaril.X86.MemEvent (Event extAccesses)
open Silmaril.X86.PureLeaf

def caller : FunctionId := ⟨1, 1079⟩
def callerExtent : Mapping := ⟨⟨.section 726, ⟨0, 0x130, by decide⟩⟩, 0x13bb8⟩

def callSite : Nat := 0x1d

/-- ET_REL offsets refer to the four-byte displacement, one byte after E8.
Symbol 24 is the local SECTION symbol at the same section offset as FUNC 25. -/
def callRelocation : ObjectRelocation := ⟨726, 0x1e, 24, 2, -4⟩

def unresolvedRelocations : List ObjectRelocation :=
  [⟨726, 0x43, 5206, 2, -4⟩, ⟨726, 0x5d, 5207, 2, -4⟩,
   ⟨726, 0x65, 5208, 2, -4⟩, ⟨726, 0x90, 5209, 2, -4⟩,
   ⟨726, 0x98, 5210, 2, -4⟩, ⟨726, 0x113, 5211, 2, -4⟩,
   ⟨726, 0x12c, 1076, 2, -4⟩]

def unrelocated : Bytes := #[0xe8, 0, 0, 0, 0]

def callWindow (file : ObjectFile) : Option Bytes :=
  file.sections[726]?.map fun s => (s.data.toList.drop callSite |>.take 5).toArray

/-- Binding to the actual ET_REL parser result. The call window is the only
caller byte range consumed by the operational cut. -/
def Bound (raw : Bytes) : Prop :=
  LeafBound raw ∧ ∃ file, readObject raw = some file ∧
    matchesExtent file caller.slot "computeYMD" callerExtent = true ∧
    callWindow file = some unrelocated ∧
    (file.symbols[callRelocation.symbol]?.map fun s =>
      (s.kind, s.binding, s.raw.sectionIndex, s.raw.value)) = some (3, 0, 20, 0) ∧
    file.relocations.filter (·.targetSection == 726) = callRelocation :: unresolvedRelocations

structure Placement where
  callerBase : Nat
  leafBase : Nat

/-- A section address pair for this cut, respecting both section alignments. -/
def placement : Placement := ⟨0x100000, 0x100140⟩

def callAddress : Nat := placement.callerBase + callSite
def continuation : Word := BitVec.ofNat 64 (callAddress + 5)
def displacement : BitVec 32 := 0x11e
def callBytes : List Byte := [0xe8, 0x1e, 0x01, 0, 0]

/-- R_X86_64_PC32 uses S + A - P, with P the address of the displacement. -/
def pc32Value (p : Placement) : Int :=
  (p.leafBase : Int) + callRelocation.addend - (p.callerBase + callRelocation.offset : Nat)

def placeWindow (p : Placement) (bytes : Bytes) : Option Bytes := do
  let value := pc32Value p
  guard (callRelocation.kind = 2 ∧ -(2 ^ 31 : Int) ≤ value ∧ value < 2 ^ 31)
  let field := BitVec.ofInt 32 value
  let displacementBytes := (List.range 4).map fun i => field.extractLsb' (8 * i) 8
  applyPatch bytes ⟨callRelocation.offset - callSite, displacementBytes.toArray⟩

def placedCall (p : Placement) : Option Bytes := placeWindow p unrelocated

def placedFromObject (raw : Bytes) : Option Bytes :=
  readObject raw >>= callWindow >>= placeWindow placement

def store (slot : Nat) : Event := ⟨.store, slot, 8, false⟩
def load (slot : Nat) : Event := ⟨.load, slot, 8, false⟩

def callImport (slot : Nat) : Import ABI Event :=
  ⟨⟨"computeYMD+0x1d:validJulianDay", (caller, callSite), some leaf⟩,
    "validJulianDay", .sysvI64ToI32, [load slot]⟩

def leafIngress (slot : Nat) : Export ABI Event :=
  { leafExport slot with
    cut := ⟨"validJulianDay:from-computeYMD", leaf, some (caller, callSite)⟩ }

def errorTail (effects : List Event) : Import ABI Event :=
  ⟨⟨"computeYMD+0x12b:datetimeError", (caller, 0x12b), some ⟨2, 1077⟩⟩,
    "datetimeError", .sysvDatePtrToVoid, effects⟩

def siblings (slot : Nat) (tailEffects : List Event) : Shape ABI Event :=
  let callerShape : Shape ABI Event :=
    ⟨[caller], [], [callImport slot, errorTail tailEffects], [], store slot :: tailEffects⟩
  let calleeShape := { leafShape slot with exports := [leafExport slot, leafIngress slot] }
  callerShape.append calleeShape

def binding (slot : Nat) : Binding ABI Event := ⟨callImport slot, leafIngress slot⟩

def policy (slot : Nat) : LinkPolicy ABI Event Placement where
  permits b := b = binding slot
  placed p _ :=
    p.callerBase % 16 = 0 ∧ p.leafBase % 16 = 0 ∧
    p.callerBase + callerExtent.code.range.stop ≤ p.leafBase ∧ p.leafBase + 20 < 2 ^ 47 ∧
    placedCall p = some callBytes.toArray ∧
    (BitVec.ofNat 64 (p.callerBase + callSite + 5) + displacement.signExtend 64) =
      BitVec.ofNat 64 p.leafBase

def link (slot : Nat) (tailEffects : List Event) :
    LinkWitness (siblings slot tailEffects) (policy slot) where
  bindings := [binding slot]
  placement := placement
  checked := by
    simp [planValid, Binding.Compatible, Binding.wire, binding, siblings, Shape.append,
      callImport, leafIngress, leafShape, leafExport, caller, leaf, load]
  permits _ listed := List.mem_singleton.mp listed
  placed := by
    simp only [policy]
    decide +kernel

def stackSlot (pre : MState) : Nat := (pre.core.read .rsp - 8#64).toNat

/-- Entry is at the admitted CALL cut, with the scalar argument already in
RDI. The executable window and leaf are mapped, and a disjoint stack slot
is readable and writable. -/
structure Ready (raw : Bytes) (pre : MState) : Prop where
  atCall : pre.core.rip = BitVec.ofNat 64 callAddress
  callMapped : ∃ bytes, placedFromObject raw = some bytes ∧
    pre.memory.fetchBytes callAddress 5 = some bytes.toList
  leafMapped : (object.atBias placement.leafBase).LoadedIn pre.memory
  aligned : (stackSlot pre) % 16 = 8
  stackFits : stackSlot pre + 8 < 2 ^ 47
  readable : pre.memory.Permitted .read (stackSlot pre) 8
  writable : pre.memory.Permitted .write (stackSlot pre) 8
  separate : stackSlot pre + 8 ≤ placement.leafBase ∨ placement.leafBase + 20 ≤ stackSlot pre

/-- Exactly the caller's native CALL retirement. Its trace is extracted from
the decoded instruction and the pre-state. -/
def CallerStep (raw : Bytes) (slot : Nat) : Step MState Event :=
  fun f pre trace move next =>
    f = caller ∧ Ready raw pre ∧ stackSlot pre = slot ∧
    Silmaril.X86.Ext.step continuation pre = .retired next ∧
    trace = extAccesses (.call displacement) pre.core 5 ∧
    move = .openPort (callImport slot).cut.name

def assemblyStep (raw : Bytes) (slot : Nat) : Step MState Event :=
  fun f pre trace move next => CallerStep raw slot f pre trace move next ∨
    (assembly slot).step (MachineStep placement.leafBase slot continuation) f pre trace move next

def irStep (raw : Bytes) (slot : Nat) : Step MState Event :=
  fun f pre trace move next => CallerStep raw slot f pre trace move next ∨
    (registerIR slot).step (IRStep continuation) f pre trace move next

end Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Call
