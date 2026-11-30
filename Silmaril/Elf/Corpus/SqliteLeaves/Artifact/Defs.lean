module

public import Silmaril.Elf.Corpus.SqliteLeaves.Defs
public import Silmaril.Elf.Parse.Defs

@[expose] public section

namespace Silmaril.Elf.Corpus.SqliteLeaves

open Silmaril.X86 (Byte Word MState)
open Silmaril.X86.Ext (Loaded)
open Silmaril.X86.Link (Blob)
open Silmaril.Elf.Link.DynElf (Rd blobRead)
open Silmaril.Elf.Link.DynElf.Elf (DT_RELASZ DT_PLTRELSZ)

inductive Profile where
  | corpusGccO2 | matrixClangO2
  deriving DecidableEq

def Profile.sha256 : Profile → String
  | .corpusGccO2 => "fcdd0cd75ea98cee14f2743832c6ad2ed4dd4229e2b5093f8bce7dc33c9c17f8"
  | .matrixClangO2 => "9b61e3043068618f03016f856ac61f3ff2a5ecbf029864e6ab38934bf1804d37"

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
  ⟨p.sha256, e.name, e.request.ruleId, e.request.contractId⟩

def Candidate.request (row : Candidate) : RuleRequest := ⟨row.ruleId, row.contractId⟩

/-- The function object produced for a symbol by the pinned ELF fixture.
Its region address is the link-time virtual address. -/
def elfFunction (p : Profile) (e : Entry) (bytes : List Byte) : FunctionObject :=
  ⟨e.name, ⟨e.address p, bytes⟩, 0, .sysv64, []⟩

/-- A provisional artifact row selects an approved function and request. -/
def accepts (p : Profile) (e : Entry) (row : Candidate) (code : List Byte) : Bool :=
  decide (row.artifactDigest = p.sha256 ∧ row.entryId = e.name ∧
    check (elfFunction p e code) row.request = some e)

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

/-- Check the dynamic relocation tables used by these two linked ELFs. The
supported AMD64 kinds write eight bytes each. Every write must miss all three
selected function spans. -/
def relocationReader (p : Profile) : Rd Unit := do
  let d ← Link.DynElf.Elf.dynInfo
  -- The fixture admits RELA only, with no DT_TEXTREL or DF_TEXTREL.
  Rd.guard (d.dyn.all fun (tag, value) =>
    !([17, 18, 19, 22, 35, 36, 37].contains tag) &&
      (tag != 30 || value / 4 % 2 == 0))
  let relaSize := (d.tag DT_RELASZ).getD 0
  let pltSize := (d.tag DT_PLTRELSZ).getD 0
  Rd.guard (d.tag 9 = some 24 ∧ d.tag 20 = some 7 ∧
    relaSize % 24 = 0 ∧ pltSize % 24 = 0 ∧
    (d.tag 0x6ffffff9).getD 0 ≤ relaSize / 24)
  let (rela, plt) ← Link.DynElf.Elf.relas d
  -- R_X86_64_64, GLOB_DAT, JUMP_SLOT and RELATIVE.
  Rd.guard ((rela ++ plt).all fun r =>
    [1, 6, 7, 8].contains r.kind && decide (r.off + 8 ≤ 2^47) &&
      [.versionNumber, .threadsafe, .memRoundup].all (fun (e : Entry) =>
        decide (r.off + 8 ≤ e.address p ∨ e.address p + e.code.length ≤ r.off)))

def FileRelocations (file : Blob) (p : Profile) : Prop :=
  (relocationReader p).run (blobRead file) = some ()

/-- Extract a function object and its file offset from the checked symbol span. -/
def extractFunction (file : Blob) (p : Profile) (e : Entry) (base : Nat) :
    Option (Nat × FunctionObject) := do
  let off ← (placementReader p e base).run (blobRead file)
  let _ ← (relocationReader p).run (blobRead file)
  let code ← blobRead file off e.code.length
  return (off, elfFunction p e (Blob.bytesOf code e.code.length).toList)

/-- Runtime mapping premise for this span. The process fetches an executable copy of
the artifact bytes at the selected virtual address. -/
def MappedFromFile (file : Blob) (off len : Nat) (m : MState) (base : Word) : Prop :=
  ∃ bytes : List Byte, bytes.length = len ∧
    blobRead file off len = some (Blob.valueLE bytes) ∧ Loaded m.memory base bytes

end Silmaril.Elf.Corpus.SqliteLeaves
