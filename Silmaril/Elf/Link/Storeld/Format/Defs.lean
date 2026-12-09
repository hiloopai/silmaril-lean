module

public import Silmaril.Elf.Link.Dyn.Elf.Defs

/-! The x86-64 STORELD1 wire format and the preflight profile for storeld-run.
See fzakaria/storeld at 70cd3b59a46bb54981a105546c9d83a86f831e6e,
`include/storeld/image.h`, `tools/image.ld` and `loader/main.c`. -/

@[expose] public section

set_option autoImplicit false

namespace Silmaril.Elf.Link.Storeld

open DynElf (Rd Name blobRead leVal nm)
open DynElf.Elf (Phdr phdr u8 u16 u32 u64 cstr)
open Silmaril.X86.Link (Blob)

def ptStoreld : Nat := 0x6574534c
def imageMagic : Nat := leVal (nm "STORELD1")
def archX86_64 : Nat := 1
def archAArch64 : Nat := 2
def pageSize : Nat := 4096
def hashSize : Nat := 32
def maxImages : Nat := 256
def maxRefs : Nat := 64
def maxPhdrs : Nat := 16
def headerSize : Nat := 68
def refSize : Nat := 36
def importSize : Nat := 12
def exportSize : Nat := 8

abbrev Digest := BitVec 256

structure Header where
  magic : Nat
  arch : Nat
  flags : Nat
  slotsOff : Nat
  relroOff : Nat
  relroSize : Nat
  relrOff : Nat
  relrSize : Nat
  entry : Nat
  nrefs : Nat
  refsOff : Nat
  nimports : Nat
  importsOff : Nat
  nexports : Nat
  exportsOff : Nat
  nameOff : Nat
  deriving DecidableEq, Repr

structure Ref where
  hash : Digest
  pathOff : Nat
  path : Name
  deriving DecidableEq, Repr

structure Import where
  slot : Nat
  flags : Nat
  offset : Nat
  nameOff : Nat
  name : Name
  deriving DecidableEq, Repr

structure Export where
  offset : Nat
  nameOff : Nat
  name : Name
  deriving DecidableEq, Repr

structure Image where
  loads : List Phdr
  metadata : Phdr
  header : Header
  name : Name
  refs : List Ref
  imports : List Import
  exports : List Export
  relrTargets : List Nat
  deriving DecidableEq, Repr

def pageDown (n : Nat) : Nat := n / pageSize * pageSize
def pageUp (n : Nat) : Nat := pageDown (n + pageSize - 1)

def Image.relro (im : Image) : Nat := im.metadata.vaddr + im.header.relroOff
def Image.relr (im : Image) : Nat := im.metadata.vaddr + im.header.relrOff
def Image.entryOffset (im : Image) : Nat := im.metadata.vaddr + im.header.entry

def Image.slotAddr (im : Image) (s : Nat) : Nat := im.metadata.vaddr + im.header.slotsOff + 8 * s

def Image.maxEnd (im : Image) : Nat :=
  im.loads.foldl (fun acc p => max acc (pageUp (p.vaddr + p.memsz))) 0

def contains (start size addr width : Nat) : Prop :=
  start ≤ addr ∧ addr + width ≤ start + size

instance (start size addr width : Nat) : Decidable (contains start size addr width) :=
  inferInstanceAs (Decidable (_ ∧ _))

def apart (first firstSize second secondSize : Nat) : Prop :=
  first + firstSize ≤ second ∨ second + secondSize ≤ first

instance (first firstSize second secondSize : Nat) :
    Decidable (apart first firstSize second secondSize) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- Expand each bitmap from the previous cursor, preserving order and repeated targets. -/
def decodeRelr : Option Nat → List Nat → Option (List Nat)
  | _, [] => some []
  | cursor, word :: rest => do
    if word % 2 = 0 then
      return word :: (← decodeRelr (some (word + 8)) rest)
    else
      let addr ← cursor
      let bits := (List.range 63).filter fun bit => (word >>> (bit + 1)) % 2 == 1
      let tail ← decodeRelr (some (addr + 63 * 8)) rest
      return bits.map (fun bit => addr + 8 * bit) ++ tail

namespace Reader

def phdrs (len : Nat) : Rd (List Phdr) := do
  Rd.guard (64 ≤ len)
  Rd.guard ((← u32 0) = 0x464c457f)
  Rd.guard ((← u8 4) = 2 ∧ (← u8 5) = 1 ∧ (← u16 18) = 62)
  let off ← u64 32
  let width ← u16 54
  let count ← u16 56
  Rd.guard (56 ≤ width ∧ 0 < count ∧ count ≤ maxPhdrs ∧ off + width * count ≤ len)
  (List.range count).mapM fun i => phdr (off + width * i)

def header (o : Nat) : Rd Header := do
  return ⟨← u64 o, ← u32 (o + 8), ← u32 (o + 12), ← u32 (o + 16), ← u32 (o + 20),
    ← u32 (o + 24), ← u32 (o + 28), ← u32 (o + 32), ← u32 (o + 36), ← u32 (o + 40),
    ← u32 (o + 44), ← u32 (o + 48), ← u32 (o + 52), ← u32 (o + 56), ← u32 (o + 60),
    ← u32 (o + 64)⟩

def str (p : Phdr) (o : Nat) : Rd Name :=
  cstr (p.off + o) (p.filesz - o)

def ref (p : Phdr) (o : Nat) : Rd Ref := do
  let hash ← Rd.le o hashSize
  let off ← u32 (o + 32)
  return ⟨BitVec.ofNat 256 hash, off, ← str p off⟩

def imp (p : Phdr) (o : Nat) : Rd Import := do
  let slot ← u16 o
  let flags ← u16 (o + 2)
  let offset ← u32 (o + 4)
  let off ← u32 (o + 8)
  return ⟨slot, flags, offset, off, ← str p off⟩

def exp (p : Phdr) (o : Nat) : Rd Export := do
  let offset ← u32 o
  let off ← u32 (o + 4)
  return ⟨offset, off, ← str p off⟩

def table {α : Type} (p : Phdr) (off count width : Nat) (read : Nat → Rd α) : Rd (List α) := do
  Rd.guard (off + width * count ≤ p.filesz)
  (List.range count).mapM fun i => read (p.off + off + width * i)

/-- The relocation stream is read through its mapped file extent. It is contiguous and
file-backed in the upstream linker scripts. -/
def relr (loads : List Phdr) (addr size : Nat) : Rd (List Nat) := do
  if size = 0 then return []
  Rd.guard (size % 8 = 0)
  let p ← Rd.ofOption (loads.find? fun p => decide (contains p.vaddr p.filesz addr size))
  let words ← (List.range (size / 8)).mapM fun i => u64 (p.off + (addr - p.vaddr) + 8 * i)
  Rd.ofOption (decodeRelr none words)

def image (len : Nat) : Rd Image := do
  let ps ← phdrs len
  let loadHeaders := ps.filter (fun p => p.kind == 1)
  Rd.guard (loadHeaders.all (fun p => p.filesz ≤ p.memsz ∧ p.off + p.filesz ≤ len) = true)
  let loads := loadHeaders.filter (fun p => p.memsz != 0)
  let [p] := ps.filter (fun p => p.kind == ptStoreld) | .fail
  Rd.guard (headerSize ≤ p.filesz ∧ p.off + p.filesz ≤ len)
  let h ← header p.off
  Rd.guard (h.nrefs ≤ maxRefs)
  let refs ← table p h.refsOff h.nrefs refSize (ref p)
  let imports ← table p h.importsOff h.nimports importSize (imp p)
  let exports ← table p h.exportsOff h.nexports exportSize (exp p)
  let name ← str p h.nameOff
  let targets ← relr loads (p.vaddr + h.relrOff) h.relrSize
  return ⟨loads, p, h, name, refs, imports, exports, targets⟩

end Reader

def parse (b : Blob) : Option Image :=
  (Reader.image b.len).run (blobRead b)

/-- The load-page profile of the upstream linker scripts. Page separation matters because
the loader uses page-rounded MAP_FIXED mappings. -/
def LoadValid (b : Blob) (p : Phdr) : Prop :=
  p.filesz ≤ p.memsz ∧ p.off + p.filesz ≤ b.len ∧
  (p.filesz = 0 ∨ p.off % pageSize = p.vaddr % pageSize) ∧
  (p.flags = 5 ∧ p.filesz = p.memsz ∨ p.flags = 6)

instance (b : Blob) (p : Phdr) : Decidable (LoadValid b p) := by
  unfold LoadValid
  infer_instance

def loadPagesApart (p q : Phdr) : Prop :=
  pageUp (p.vaddr + p.memsz) ≤ pageDown q.vaddr ∨
  pageUp (q.vaddr + q.memsz) ≤ pageDown p.vaddr

instance (p q : Phdr) : Decidable (loadPagesApart p q) :=
  inferInstanceAs (Decidable (_ ∨ _))

def Image.mapped (im : Image) (flags addr width : Nat) : Prop :=
  ∃ p ∈ im.loads, p.flags = flags ∧ contains p.vaddr p.memsz addr width

instance (im : Image) (flags addr width : Nat) : Decidable (im.mapped flags addr width) := by
  unfold Image.mapped
  infer_instance

def Image.metadataMapped (im : Image) : Prop :=
  match im.loads.find? (fun p => p.flags == 5) with
  | none => False
  | some p =>
    contains p.vaddr p.filesz im.metadata.vaddr im.metadata.filesz ∧
    p.off + (im.metadata.vaddr - p.vaddr) = im.metadata.off

instance (im : Image) : Decidable im.metadataMapped := by
  unfold Image.metadataMapped
  split <;> infer_instance

/-- The endpoints include each string's terminating NUL. An empty table may
start at the end of the section, as in upstream `table_fits`. -/
def Image.MetadataBounds (im : Image) : Prop :=
  let h := im.header
  let limit := im.metadata.filesz
  headerSize ≤ limit ∧
  h.refsOff + h.nrefs * refSize ≤ limit ∧ h.nrefs = im.refs.length ∧
  h.importsOff + h.nimports * importSize ≤ limit ∧ h.nimports = im.imports.length ∧
  h.exportsOff + h.nexports * exportSize ≤ limit ∧ h.nexports = im.exports.length ∧
  h.nameOff + im.name.length < limit ∧
  (∀ r ∈ im.refs, r.pathOff + r.path.length < limit) ∧
  (∀ i ∈ im.imports, i.nameOff + i.name.length < limit) ∧
  ∀ e ∈ im.exports, e.nameOff + e.name.length < limit

instance (im : Image) : Decidable im.MetadataBounds := by
  unfold Image.MetadataBounds
  infer_instance

/-- Header invariants and the layout and target bounds for the loader's additional
reads and writes. The parse witnesses the bytes at the validated offsets. -/
def Image.Valid (im : Image) (b : Blob) : Prop :=
  let h := im.header
  (∀ p ∈ im.loads, LoadValid b p) ∧ im.loads.Pairwise loadPagesApart ∧
  im.maxEnd < 2 ^ 64 ∧ im.metadataMapped ∧ im.MetadataBounds ∧
  h.magic = imageMagic ∧ h.arch = archX86_64 ∧ h.nrefs ≤ maxRefs ∧
  h.relroSize % pageSize = 0 ∧
  (if h.relroSize = 0 then h.relroOff = 0 else
    h.relroOff ≠ 0 ∧ im.relro % pageSize = 0 ∧ im.mapped 6 im.relro h.relroSize) ∧
  (if h.nrefs = 0 then h.slotsOff = 0 else
    h.slotsOff ≠ 0 ∧ im.slotAddr 0 % 8 = 0 ∧
    contains im.relro h.relroSize (im.slotAddr 0) (8 * h.nrefs)) ∧
  h.relrSize % 8 = 0 ∧
  (h.relrSize = 0 ∨ h.relrOff ≠ 0 ∧ (im.mapped 5 im.relr h.relrSize ∨
    im.mapped 6 im.relr h.relrSize)) ∧
  (h.entry = 0 ∨ im.mapped 5 (im.metadata.vaddr + h.entry) 1) ∧
  (∀ addr ∈ im.relrTargets, addr % 8 = 0 ∧ im.mapped 6 addr 8 ∧
    (h.relrSize = 0 ∨ apart addr 8 im.relr h.relrSize)) ∧
  ∀ imp ∈ im.imports, imp.slot < h.nrefs

instance (im : Image) (b : Blob) : Decidable (im.Valid b) := by
  unfold Image.Valid
  infer_instance

/-- A successful parse with validated bounds. This is the page layout profile for
direct CLI loading with verification enabled. -/
def StoreldWf (b : Blob) : Prop := ∃ im, parse b = some im ∧ im.Valid b

def checkStoreldWf (b : Blob) : Bool :=
  match parse b with
  | none => false
  | some im => decide (im.Valid b)

end Silmaril.Elf.Link.Storeld
