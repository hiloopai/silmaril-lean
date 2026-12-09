module

public import Silmaril.Elf.Link.Storeld.Format.Defs
public import Silmaril.X86.Open9.Thms

/-! The STORELD1 image after relocation, slot binding and RELRO lockdown. A
resident image retains its mappings and immutable bytes while its writable data
can evolve. The load relation additionally fixes the initial writable data. -/

@[expose] public section

set_option autoImplicit false

namespace Silmaril.Elf.Link.Storeld

open DynElf.Elf (Phdr)
open Silmaril.X86
open Silmaril.X86.Link (Blob)
open Silmaril.Process (Memory)

structure Node where
  file : Blob
  image : Image
  digest : Digest
  targets : List Nat
  base : Word

/-- The indices are a topological order, with every dependency preceding its caller. -/
structure Closure where
  nodes : Array Node
  root : Fin nodes.size

abbrev Closure.Index (c : Closure) := Fin c.nodes.size

def Closure.node (c : Closure) (i : c.Index) : Node := c.nodes[i]

def Closure.resolve (c : Closure) (i : c.Index) (slot : Nat) : Option c.Index := do
  let target ← (c.node i).targets[slot]?
  if h : target < c.nodes.size then some ⟨target, h⟩ else none

def Closure.InSpan (c : Closure) (i : c.Index) (a : Nat) : Prop :=
  (c.node i).base.toNat ≤ a ∧ a < (c.node i).base.toNat + (c.node i).image.maxEnd

/-- Digests identify the verified input blobs. Each edge agrees with the byte
path and digest in the corresponding reference record. -/
structure Closure.Valid (c : Closure) : Prop where
  cap : c.nodes.size ≤ maxImages
  parsed : ∀ i, parse (c.node i).file = some (c.node i).image
  checked : ∀ i, (c.node i).image.Valid (c.node i).file
  aligned : ∀ i, (c.node i).base.toNat % pageSize = 0
  bounded : ∀ i, (c.node i).base.toNat + (c.node i).image.maxEnd ≤ 2 ^ 64
  paths : ∀ i j, (c.node i).image.name = (c.node j).image.name → i = j
  disjoint : ∀ i j, i ≠ j → apart (c.node i).base.toNat (c.node i).image.maxEnd
    (c.node j).base.toNat (c.node j).image.maxEnd
  edges : ∀ i, (c.node i).targets.length = (c.node i).image.refs.length
  resolves : ∀ i s r, (c.node i).image.refs[s]? = some r →
    ∃ j, c.resolve i s = some j ∧ j.val < i.val ∧
      r.path = (c.node j).image.name ∧ r.hash = (c.node j).digest

/-- Byte value before relocation, including the zero-filled tail of a writable load. -/
def fileByte (b : Blob) (ph : Phdr) (addr : Nat) : Byte :=
  if addr < ph.vaddr + ph.filesz then Blob.byteAt b.n (ph.off + (addr - ph.vaddr)) else 0

/-- RELR words are incremented modulo 2^64. Repeated targets are incremented
once per occurrence. Validated targets are aligned, so distinct words cannot overlap. -/
def relocatedByte (b : Blob) (im : Image) (base : Word) (p : Phdr) (v : Nat) : Byte :=
  match im.relrTargets.find? (fun a => decide (a ≤ v ∧ v < a + 8)) with
  | none => fileByte b p v
  | some a =>
    let old := Ext.leValue (List.ofFn fun k : Fin 8 => fileByte b p (a + k))
    let count := im.relrTargets.count a
    Silmaril.Machine.LittleEndian.wordByte (BitVec.ofNat 64 old + base * BitVec.ofNat 64 count) (v - a)

def Image.inRelro (im : Image) (v : Nat) : Bool :=
  decide (im.relro ≤ v ∧ v < im.relro + im.header.relroSize)

def Image.inSlots (im : Image) (v : Nat) : Prop :=
  im.slotAddr 0 ≤ v ∧ v < im.slotAddr 0 + 8 * im.header.nrefs

def Image.writable (im : Image) (p : Phdr) (v : Nat) : Bool :=
  (p.flags == 6) && !im.inRelro v

def Image.owns (im : Image) (base : Word) (a : Nat) : Prop :=
  ∃ p ∈ im.loads, ∃ v, p.vaddr ≤ v ∧ v < p.vaddr + p.memsz ∧
    a = base.toNat + v ∧ im.writable p v = true

structure Image.Resident (im : Image) (b : Blob) (base : Word) (mem : Memory) : Prop where
  bounded : ∀ p ∈ im.loads, base.toNat + (p.vaddr + p.memsz) ≤ 2 ^ 64
  permissions : ∀ p ∈ im.loads, ∀ v, p.vaddr ≤ v → v < p.vaddr + p.memsz →
    mem.permits .read (base.toNat + v) = true ∧
    mem.permits .write (base.toNat + v) = im.writable p v ∧
    mem.permits .execute (base.toNat + v) = (p.flags == 5)
  code : ∀ p ∈ im.loads, p.flags = 5 → ∀ v, p.vaddr ≤ v → v < p.vaddr + p.memsz →
    mem.bytes.get? (base.toNat + v) = some (fileByte b p v)
  relro : ∀ p ∈ im.loads, p.flags = 6 → ∀ v, p.vaddr ≤ v → v < p.vaddr + p.memsz →
    im.inRelro v = true → ¬ im.inSlots v →
    mem.bytes.get? (base.toNat + v) = some (relocatedByte b im base p v)

def Closure.slotAddress (c : Closure) (i : c.Index) (slot : Nat) : Word :=
  (c.node i).base + BitVec.ofNat 64 ((c.node i).image.slotAddr slot)

/-- A slot write overrides any previous relocation on its bytes. -/
structure StoreldResident (c : Closure) (m : MState) : Prop where
  images : ∀ i, (c.node i).image.Resident (c.node i).file (c.node i).base m.memory
  slot : ∀ i s j, c.resolve i s = some j →
    m.memory.readBytes (c.slotAddress i s).toNat 8 = some (Ext.leBytes (c.node j).base 8)
  locked : ∀ i s j, c.resolve i s = some j → ∀ k < 8,
    c.InSpan i ((c.slotAddress i s).toNat + k) ∧
    m.memory.permits .write ((c.slotAddress i s).toNat + k) = false

structure StoreldLoaded (c : Closure) (m : MState) : Prop where
  valid : c.Valid
  resident : StoreldResident c m
  data : ∀ i p, p ∈ (c.node i).image.loads → ∀ v, p.vaddr ≤ v → v < p.vaddr + p.memsz →
    (c.node i).image.writable p v = true →
    m.memory.bytes.get? ((c.node i).base.toNat + v) =
      some (relocatedByte (c.node i).file (c.node i).image (c.node i).base p v)

/-- A byte listing certified against one executable load of the file. -/
def Image.CodeAt (im : Image) (b : Blob) (off : Nat) (code : List Byte) : Prop :=
  ∃ p ∈ im.loads, p.flags = 5 ∧ contains p.vaddr p.memsz off code.length ∧
    ∀ k : Fin code.length, fileByte b p (off + k.val) = code[k]

/-- The importer records the actual displacement and the assembler's ADD encoding.
Import offsets are nonnegative, so the signed immediates must represent them exactly. -/
structure Stub where
  offset : Nat
  imported : Import
  disp : BitVec 32
  shortAdd : Bool := false
  deriving DecidableEq, Repr

def Stub.movInstr (s : Stub) : Ext.Instr := .load .q .r11 (Ext.Mem.ofRip s.disp)

def Stub.addInstr (s : Stub) : Ext.Instr :=
  if s.shortAdd then .aluI8 .q .add (.reg .r11) (BitVec.ofNat 8 s.imported.offset)
  else .aluI .q .add (.reg .r11) (BitVec.ofNat 32 s.imported.offset)

def Stub.addBytes (s : Stub) : List Byte :=
  if s.imported.offset = 0 then [] else Ext.encode s.addInstr

def stubJump : List Byte := [0x41, 0xff, 0xe3]

def Stub.bytes (s : Stub) : List Byte :=
  Ext.encode s.movInstr ++ s.addBytes ++ stubJump

def Stub.steps (s : Stub) : Nat := if s.imported.offset = 0 then 2 else 3

structure Stub.Valid (s : Stub) (im : Image) (b : Blob) : Prop where
  imported : s.imported ∈ im.imports
  slot : s.imported.slot < im.header.nrefs
  displacement : (s.offset : Int) + 7 + s.disp.toInt = im.slotAddr s.imported.slot
  immediate : s.imported.offset < (if s.shortAdd then 2 ^ 7 else 2 ^ 31)
  code : im.CodeAt b s.offset s.bytes

/-- Exact architectural result. ADD sets CF, PF, AF, ZF, SF and OF through
`Ext.addFlagsN`. The short stub preserves the entry flags. -/
def Stub.result (s : Stub) (target : Word) (m : MState) : MState :=
  let addr := target + BitVec.ofNat 64 s.imported.offset
  ⟨{ m.core.write .r11 addr with
      rip := addr
      flags := if s.imported.offset = 0 then m.core.flags
        else Ext.addFlagsN target (BitVec.ofNat 64 s.imported.offset) }, m.memory⟩

end Silmaril.Elf.Link.Storeld
