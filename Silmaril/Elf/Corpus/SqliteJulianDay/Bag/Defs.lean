module

public import Silmaril.Elf.Corpus.SqliteJulianDay.Defs
public import Silmaril.Machine.Region.Defs
public import Silmaril.Semantics.FunctionBag.Defs

@[expose] public section

namespace Silmaril.Elf.Corpus.SqliteJulianDay.Bag

open Silmaril.Formats.ELF (Bytes ObjectFile)
open Silmaril.Machine.Region (Mapping)
open Silmaril.Semantics.FunctionBag
open Silmaril.X86 (MState Word)
open Silmaril.X86.MemEvent (Event)
open Silmaril.X86.PureLeaf

inductive ABI where
  | sysvI64ToI32
  | sysvDatePtrToVoid
  deriving DecidableEq

/-- Owner 0 is the leaf component in the pinned retention object.
The slot is the ELF symbol-table index. -/
def leaf : FunctionId := ⟨0, 25⟩

def leafExtent : Mapping := ⟨⟨.section 20, ⟨0, 20, by decide⟩⟩, 0x3c8⟩

def leafExport (slot : Nat) : Export ABI Event :=
  ⟨⟨"validJulianDay", leaf, none⟩, "validJulianDay", .sysvI64ToI32,
    [⟨.load, slot, 8, false⟩]⟩

def leafShape (slot : Nat) : Shape ABI Event :=
  ⟨[leaf], [], [], [leafExport slot], (leafExport slot).effects⟩

def assembly (slot : Nat) : Silmaril.Semantics.FunctionBag.Bag (leafShape slot) FunctionObject Mapping :=
  ⟨fun _ => object, []⟩

def registerIR (slot : Nat) :
    Silmaril.Semantics.FunctionBag.Bag (leafShape slot) (List RegisterOp) Mapping :=
  ⟨fun _ => candidate, []⟩

def sameInterface (slot : Nat) : Matching (leafShape slot) (leafShape slot) where
  rename := ⟨id, id⟩
  members _ h := h
  wires _ h := (List.not_mem_nil h).elim
  imports _ h := (List.not_mem_nil h).elim
  exports o h := by
    have : o = leafExport slot := List.mem_singleton.mp h
    subst o
    exact h
  effects _ h := h

/-- Identify a local function filling its executable PROGBITS section. -/
def matchesExtent (file : ObjectFile) (symbol : Nat) (name : String) (extent : Mapping) : Bool :=
  match extent.code.space with
  | .virtual => false
  | .section index => (do
    let sym ← file.symbols[symbol]?
    let part ← file.sections[index]?
    let elfName (s : String) := s.toUTF8.data.toList.map (BitVec.ofNat 8 ∘ UInt8.toNat)
    return decide (sym.name = elfName name ∧ sym.kind = 2 ∧ sym.binding = 0 ∧
      sym.raw.sectionIndex = index ∧ sym.raw.value = extent.code.range.start ∧
      sym.raw.size = extent.code.range.stop ∧ extent.code.range.start = 0 ∧
      part.name = elfName (".text." ++ name) ∧ part.header.kind = 1 ∧ part.header.flags % 8 = 6 ∧
      part.header.alignment = 16 ∧ part.header.offset = extent.fileOffset ∧ part.header.size = sym.raw.size ∧
      part.data.size = sym.raw.size)).getD false

/-- Bind the exact section and symbol coordinates as well as the checked body. -/
def LeafBound (raw : Bytes) : Prop :=
  ∃ file, Silmaril.Formats.ELF.readObject raw = some file ∧
    extract file = some object ∧ matchesExtent file leaf.slot "validJulianDay" leafExtent = true

/-- Four actual retirements and a RET. The FirstReturn constructors justify
the exact data accesses, with fetch tracked separately. -/
def MachineStep (base slot : Nat) (exit : Word) (body : FunctionObject)
    (before : MState) (trace : List Event) (move : Transfer) (after : MState) : Prop :=
  EntryMapped body base before ∧ FirstReturn exit slot 4 before after ∧
    trace = [⟨.load, slot, 8, false⟩] ∧ move = .returned

def IRStep (exit : Word) (ops : List RegisterOp)
    (before : MState) (trace : List Event) (move : Transfer) (after : MState) : Prop :=
  after = finishRegisters before exit (evalRegisterOps ops before.core) ∧
    trace = [⟨.load, (before.core.read .rsp).toNat, 8, false⟩] ∧ move = .returned

def Admitted (base slot : Nat) (exit : Word) (f : FunctionId) (m : MState) : Prop :=
  f = leaf ∧ EntryMapped object base m ∧ CallReady m exit ∧ (m.core.read .rsp).toNat = slot

end Silmaril.Elf.Corpus.SqliteJulianDay.Bag
