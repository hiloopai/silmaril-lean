module

public import Silmaril.Elf.Facts.Defs
public import Silmaril.X86.Ext.SymExec
public import Silmaril.X86.Ext.Decode

@[expose] public section

namespace Silmaril.Elf.Corpus.SqliteLeaves

open Silmaril.X86 (Byte Word State MState Flags)
open Silmaril.Machine.LittleEndian (encodeWords)
open Silmaril.X86.Ext (logicFlagsN Loaded)
open Silmaril.X86.Link (Blob)
open Silmaril.Elf.Link.DynElf (Rd blobRead)

inductive Profile where
  | corpusGccO2 | matrixClangO2
  deriving DecidableEq

def Profile.sha256 : Profile → String
  | .corpusGccO2 => "fcdd0cd75ea98cee14f2743832c6ad2ed4dd4229e2b5093f8bce7dc33c9c17f8"
  | .matrixClangO2 => "9b61e3043068618f03016f856ac61f3ff2a5ecbf029864e6ab38934bf1804d37"

inductive Entry where
  | versionNumber | threadsafe | memRoundup
  deriving DecidableEq

def Entry.name : Entry → String
  | .versionNumber => "sqlite3_libversion_number"
  | .threadsafe => "sqlite3_threadsafe"
  | .memRoundup => "sqlite3MemRoundup"

def Entry.code : Entry → List Byte
  | .versionNumber => [0xb8, 0xb1, 0x99, 0x2e, 0, 0xc3]
  | .threadsafe => [0xb8, 1, 0, 0, 0, 0xc3]
  | .memRoundup => [0x8d, 0x47, 0x07, 0x83, 0xe0, 0xf8, 0xc3]

def Entry.address : Profile → Entry → Nat
  | .corpusGccO2, .versionNumber => 0x13820
  | .corpusGccO2, .threadsafe => 0x13830
  | .corpusGccO2, .memRoundup => 0xff10
  | .matrixClangO2, .versionNumber => 0x21b50
  | .matrixClangO2, .threadsafe => 0x21b60
  | .matrixClangO2, .memRoundup => 0xf8a80

/-- Symbol-table section and record index. Internal functions use the static table. -/
def Entry.symbol : Profile → Entry → Nat × Nat
  | .corpusGccO2, .versionNumber => (3, 311)
  | .corpusGccO2, .threadsafe => (3, 334)
  | .corpusGccO2, .memRoundup => (26, 6)
  | .matrixClangO2, .versionNumber => (3, 306)
  | .matrixClangO2, .threadsafe => (3, 329)
  | .matrixClangO2, .memRoundup => (32, 1504)

/-- Fields of one candidate mapping row. The digest field is an identifier here. -/
structure Candidate where
  artifactDigest : String
  entryId : String
  ruleId : String
  contractId : String
  deriving DecidableEq

def approved (p : Profile) (e : Entry) : Candidate :=
  ⟨p.sha256, e.name,
    if e = .memRoundup then "lea-and-ret" else "mov-imm32-ret",
    if e = .memRoundup then "roundup8-logic-flags" else "constant-preserve-flags"⟩

/-- A finite allowlist followed by an exact byte-template match. -/
def accepts (p : Profile) (e : Entry) (row : Candidate) (code : List Byte) : Bool :=
  decide (row = approved p e ∧ code = e.code)

/-- Check AMD64 Linux shared-object placement and the exact function symbol.
Return its file offset. The entry must have a unique covering load mapping. -/
def placementReader (p : Profile) (e : Entry) (base : Nat) : Rd Nat := do
  let hdr ← Parse.header
  Rd.guard (hdr.fileType = 3 ∧ hdr.machine = 62 ∧ hdr.version = 1 ∧ hdr.headerSize = 64 ∧
    hdr.osABI = 0 ∧ hdr.sectionEntrySize = 64 ∧ base % 4096 = 0)
  let phdrs ← Parse.phdrs hdr
  let loads := phdrs.filter (·.kind == 1)
  for ph in loads do
    Rd.guard (ph.fileSize ≤ ph.memorySize ∧ base + ph.virtualAddress + ph.memorySize ≤ 2^47 ∧
      ph.alignment = 4096 ∧ ph.offset % 4096 = ph.virtualAddress % 4096)
    if ph.fileSize ≠ 0 then
      let _ ← Rd.le (ph.offset + ph.fileSize - 1) 1
      pure ()
  let v := e.address p
  let len := e.code.length
  let overlapping := loads.filter (fun ph =>
    decide (ph.virtualAddress < v + len ∧ v < ph.virtualAddress + ph.memorySize))
  let [ph] := overlapping | .fail
  Rd.guard (ph.flags = 5 ∧ ph.virtualAddress ≤ v ∧ v + len ≤ ph.virtualAddress + ph.fileSize)
  let off := ph.offset + (v - ph.virtualAddress)
  let (table, index) := e.symbol p
  Rd.guard (table < hdr.sectionCount)
  let readSection (i : Nat) := Parse.shdr (hdr.sectionOffset + 64 * i)
  let syms ← readSection table
  Rd.guard (syms.kind = (if e = .memRoundup then 2 else 11) ∧ syms.entrySize = 24 ∧
    24 * (index + 1) ≤ syms.size ∧ syms.link < hdr.sectionCount)
  let strs ← readSection syms.link
  Rd.guard (strs.kind = 3)
  let sym ← Parse.symbol strs (syms.offset + 24 * index)
  Rd.guard (sym.name = e.name.toUTF8.data.toList.map (fun b => BitVec.ofNat 8 b.toNat) ∧
    sym.kind = 2 ∧ sym.binding = (if e = .memRoundup then 0 else 1) ∧
    sym.raw.value = v ∧ sym.raw.size = len ∧
    0 < sym.raw.sectionIndex ∧ sym.raw.sectionIndex < hdr.sectionCount)
  let text ← readSection sym.raw.sectionIndex
  Rd.guard (text.kind = 1 ∧ text.flags = 6 ∧ text.address ≤ v ∧
    v + len ≤ text.address + text.size ∧ off = text.offset + (v - text.address))
  pure off

/-- The symbol and placement are checked independently of its expected instruction bytes. -/
def FileEntry (file : Blob) (p : Profile) (e : Entry) (base off : Nat) : Prop :=
  (placementReader p e base).run (blobRead file) = some off ∧
    blobRead file off e.code.length = some (Blob.valueLE e.code)

/-- Runtime mapping premise for this span. The process fetches an executable copy of
the artifact bytes at the selected virtual address. -/
def MappedFromFile (file : Blob) (off len : Nat) (m : MState) (base : Word) : Prop :=
  ∃ bytes : List Byte, bytes.length = len ∧
    blobRead file off len = some (Blob.valueLE bytes) ∧ Loaded m.memory base bytes

/-- SysV entry stack for a frame-free leaf, with a nonwrapping pop in the lower
canonical address range. The model reads the return word little-endian. -/
structure CallReady (m : MState) (exit : Word) : Prop where
  aligned : (m.core.read .rsp).toNat % 16 = 8
  stackFits : (m.core.read .rsp).toNat + 8 < 2^47
  exitFits : exit.toNat < 2^47
  returnSlot : m.memory.readBytes (m.core.read .rsp).toNat 8 = some (encodeWords [exit])

instance (m : MState) (exit : Word) : Decidable (CallReady m exit) :=
  decidable_of_iff
    ((m.core.read .rsp).toNat % 16 = 8 ∧ (m.core.read .rsp).toNat + 8 < 2^47 ∧
      exit.toNat < 2^47 ∧
      m.memory.readBytes (m.core.read .rsp).toNat 8 = some (encodeWords [exit]))
    ⟨fun ⟨a, s, e, r⟩ => ⟨a, s, e, r⟩, fun h => ⟨h.aligned, h.stackFits, h.exitFits, h.returnSlot⟩⟩

/-- The register-only value expression projected from a decoded LEA/AND/RET leaf. -/
structure RoundupExpr where
  addend : BitVec 32
  mask : BitVec 32
  deriving DecidableEq

def RoundupExpr.eval (expr : RoundupExpr) (x : BitVec 32) : BitVec 32 :=
  (x + expr.addend) &&& expr.mask

/-- Lift only the operand form used by the rounding leaf. The existing decoder
checks the encodings and consumes the complete span. -/
def liftRoundup (code : List Byte) : Option RoundupExpr :=
  match Silmaril.X86.Ext.decodeAll code.length code with
  | some [.lea .d .rax addr, .aluI8 .d .and (.reg .rax) mask, .ret] =>
    if addr.base = .reg .rdi ∧ addr.index = none then
      some ⟨addr.disp, mask.signExtend 32⟩
    else none
  | _ => none

/-- Total machine result. The signed allocation-size interpretation is bounded
separately because the x86 add in LEA is modular. -/
def roundup8 (x : BitVec 32) : BitVec 32 := ((x + 7#32) >>> 3) <<< 3

def Entry.result (e : Entry) (s : State) : BitVec 32 :=
  match e with
  | .versionNumber => 3054001
  | .threadsafe => 1
  | .memRoundup => roundup8 ((s.read .rdi).setWidth 32)

def Entry.flags (e : Entry) (s : State) : Flags :=
  match e with
  | .memRoundup => logicFlagsN (e.result s)
  | _ => s.flags

/-- Full final state in the named machine model. Only RAX, RSP, RIP and the
specified flags can change. In particular, the memory object and FS base are preserved. -/
def Entry.final (e : Entry) (m : MState) (exit : Word) : MState :=
  ⟨{ ((m.core.write .rax ((e.result m.core).setWidth 64)).write .rsp
        (m.core.read .rsp + 8#64)) with rip := exit, flags := e.flags m.core }, m.memory⟩

end Silmaril.Elf.Corpus.SqliteLeaves
