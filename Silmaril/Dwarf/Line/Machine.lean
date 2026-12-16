module

/-!
# DWARF 4 and 5 §6.2 line number machine

Address arithmetic is checked, never wrapped. The matrix retains coincident
rows, line zero and every sequence boundary in producer order.
-/

@[expose] public section

namespace Silmaril.Dwarf.Line

/-- The version of the line table itself, independent of the CU version. -/
inductive Version where
  | v4 | v5
  deriving DecidableEq, Repr

/-- Paths are uninterpreted bytes. No UTF-8 replacement or host filesystem access. -/
abbrev Path := List UInt8

/-- Uninterpreted vendor metadata. References retain their encoded index or offset. -/
inductive Datum where
  | unsigned (n : Nat) | signed (n : Int) | octets (bytes : List UInt8)
  deriving DecidableEq, Repr

structure Extension where
  content : Nat
  form : Nat
  datum : Datum
  deriving DecidableEq, Repr

/-- A file in the header or introduced by DWARF 4 DW_LNE_define_file. -/
structure File where
  name : Path
  directory : Nat := 0
  timestamp : Option (Nat ⊕ List UInt8) := none
  size : Option Nat := none
  md5 : Option (List UInt8) := none
  extensions : Array Extension := #[]
  deriving DecidableEq, Repr

/-- Preserve the schema, including the distinction between a missing
directory index and an explicit zero. -/
structure DescribedTable where
  schema : Array (Nat × Nat)
  entries : Array File
  deriving Repr

/-- Machine parameters and input tables. Directory zero is made explicit in both versions. -/
structure Header where
  version : Version
  addressSize : Nat
  minLength : Nat
  maxOps : Nat
  defaultStmt : Bool
  lineBase : Int
  lineRange : Nat
  opcodeBase : Nat
  directories : Array Path
  files : Array File
  /-- V5 directories include optional metadata. Paths are projected into directories. -/
  directoryTable : Option DescribedTable := none
  fileSchema : Array (Nat × Nat) := #[]
  deriving Repr

/-- Bounds for the supported flat-address machine. -/
def Header.valid (h : Header) : Bool :=
  h.addressSize ∈ [1, 2, 4, 8] &&
  [h.minLength, h.maxOps, h.lineRange, h.opcodeBase].all (fun n => 0 < n && n ≤ 255) &&
  -128 ≤ h.lineBase && h.lineBase ≤ 127

/-- File register lookup. In v4 zero is never aliased to the first file. -/
def Version.file? (v : Version) (files : Array File) (index : Nat) : Option File :=
  match v, index with
  | .v4, 0 => none
  | .v4, n + 1 => files[n]?
  | .v5, n => files[n]?

/-- Operation pointers are lexicographically ordered within each sequence. -/
structure PC where
  address : Nat
  opIndex : Nat := 0
  deriving DecidableEq, Repr

def PC.before (a b : PC) : Prop :=
  a.address < b.address ∨ (a.address = b.address ∧ a.opIndex < b.opIndex)

instance (a b : PC) : Decidable (a.before b) := inferInstanceAs (Decidable (_ ∨ _))

/-- DWARF §6.2.5.1. The quotient counts instructions, the remainder counts slots. -/
def PC.advance (p : PC) (h : Header) (n : Nat) : PC :=
  let total := p.opIndex + n
  ⟨p.address + h.minLength * (total / h.maxOps), total % h.maxOps⟩

/-- All meaningful registers of a non-terminal row (Table 6.3). -/
structure Registers where
  pc : PC := ⟨0, 0⟩
  file : Nat := 1
  line : Nat := 1
  column : Nat := 0
  isStmt : Bool
  basicBlock : Bool := false
  prologueEnd : Bool := false
  epilogueBegin : Bool := false
  isa : Nat := 0
  discriminator : Nat := 0
  deriving DecidableEq, Repr

/-- Table 6.4 initializes file to one even in DWARF 5. -/
def Header.initial (h : Header) : Registers := { isStmt := h.defaultStmt }

/-- These registers describe only the emitted row. -/
def Registers.afterCopy (r : Registers) : Registers :=
  { r with basicBlock := false, prologueEnd := false, epilogueBegin := false, discriminator := 0 }

/-- A source identity within a linked image. Clients can interpret the three
path components using the target's rules and an independent image location. -/
structure FileKey where
  compilationDir : Path
  directory : Path
  name : Path
  deriving DecidableEq, Repr

/-- Resolve both indices before a row may claim source information. Directory
zero uses the compilation directory alone, without duplicating it. -/
def Header.resolve (h : Header) (files : Array File) (index : Nat) : Option FileKey := do
  let file ← h.version.file? files index
  let base ← h.directories[0]?
  let dir ← h.directories[file.directory]?
  return ⟨base, if file.directory == 0 then [] else dir, file.name⟩

/-- Ordinary matrix row, with the resolved file identity at emission time. -/
structure Row where
  regs : Registers
  key : FileKey
  deriving DecidableEq, Repr

/-- Only the first excluded byte address is meaningful at end_sequence. -/
inductive Entry where
  | row (value : Row)
  | stop (address : Nat)
  deriving DecidableEq, Repr

def Entry.pc : Entry → PC
  | .row r => r.regs.pc
  | .stop a => ⟨a, 0⟩

/-- Line IR. Special opcodes retain the actual byte including opcode_base. -/
inductive Op where
  | copy | advancePC (ops : Nat) | advanceLine (delta : Int)
  | setFile (index : Nat) | setColumn (column : Nat) | negateStmt | basicBlock
  | constAddPC | fixedAdvancePC (bytes : Nat) | prologueEnd | epilogueBegin | setIsa (isa : Nat)
  | special (byte : UInt8)
  | endSequence | setAddress (address : Nat) | defineFile (file : File)
  | setDiscriminator (value : Nat)
  deriving Repr

/-- Rejected IR, distinct from successfully emitted line zero or an uncovered PC. -/
inductive Fault where
  | parameters | operand | badFile | lineUnderflow | addressOverflow
  | backwards | unterminated
  deriving DecidableEq, Repr

structure State where
  regs : Registers
  files : Array File
  reversed : List Entry := []
  pending : Bool := false
  deriving Repr

def State.start (h : Header) : State := { regs := h.initial, files := h.files }

def State.move (s : State) (h : Header) (pc : PC) : Except Fault State :=
  if pc.address ≥ 2 ^ (8 * h.addressSize) then .error .addressOverflow
  else if pc.before s.regs.pc then .error .backwards
  else .ok { s with regs.pc := pc }

def State.addLine (s : State) (delta : Int) : Except Fault State :=
  let line := s.regs.line + delta
  if line < 0 then .error .lineUnderflow else .ok { s with regs.line := line.toNat }

def State.emit (s : State) (h : Header) : Except Fault State :=
  match h.resolve s.files s.regs.file with
  | none => .error .badFile
  | some key => .ok { s with regs := s.regs.afterCopy, reversed := .row ⟨s.regs, key⟩ :: s.reversed }

/-- An end marker excludes all slots at this address. -/
def State.close (s : State) (h : Header) : Except Fault State :=
  let stop := Entry.stop s.regs.pc.address
  let result : State := { regs := h.initial, files := s.files, reversed := stop :: s.reversed }
  match s.reversed.head? with
  | some (.row last) =>
    if stop.pc.before last.regs.pc then .error .backwards else .ok result
  | _ => .ok result

def Header.validFile (h : Header) (f : File) : Bool :=
  !f.name.isEmpty && f.directory < h.directories.size

/-- Single instruction semantics. Sequence reset preserves dynamic file additions. -/
def step (h : Header) (input : State) (op : Op) : Except Fault State := do
  let s := { input with pending := true }
  let pc := s.regs.pc
  match op with
  | .copy => s.emit h
  | .advancePC n => s.move h (pc.advance h n)
  | .advanceLine n => s.addLine n
  | .setFile n => return { s with regs.file := n }
  | .setColumn n => return { s with regs.column := n }
  | .negateStmt => return { s with regs.isStmt := !s.regs.isStmt }
  | .basicBlock => return { s with regs.basicBlock := true }
  | .constAddPC => s.move h (pc.advance h ((255 - h.opcodeBase) / h.lineRange))
  | .fixedAdvancePC n =>
    if n > 65535 then throw .operand
    s.move h ⟨pc.address + n, 0⟩
  | .prologueEnd => return { s with regs.prologueEnd := true }
  | .epilogueBegin => return { s with regs.epilogueBegin := true }
  | .setIsa n => return { s with regs.isa := n }
  | .special byte =>
    if byte.toNat < h.opcodeBase then throw .operand
    let adjusted := byte.toNat - h.opcodeBase
    let moved ← s.move h (pc.advance h (adjusted / h.lineRange))
    let changed ← moved.addLine (h.lineBase + Int.ofNat (adjusted % h.lineRange))
    changed.emit h
  | .endSequence => s.close h
  | .setAddress a => s.move h ⟨a, 0⟩
  | .defineFile f =>
    if h.version ≠ .v4 then throw .operand
    if !h.validFile f then throw .badFile
    return { s with files := s.files.push f }
  | .setDiscriminator n => return { s with regs.discriminator := n }

/-- Relational execution, including non-emitting instructions. -/
inductive Executes (h : Header) : State → List Op → State → Prop where
  | nil (s) : Executes h s [] s
  | cons {s mid finalState op ops} :
      step h s op = .ok mid → Executes h mid ops finalState → Executes h s (op :: ops) finalState

/-- Checked output in stream order, with the final file table. -/
structure Matrix where
  files : Array File
  entries : List Entry
  deriving Repr

def State.finish (s : State) : Matrix := ⟨s.files, s.reversed.reverse⟩

/-- Structural machine conformance for this IR profile. Source truth is separate. -/
def Produces (h : Header) (ops : List Op) (m : Matrix) : Prop :=
  h.valid ∧ h.files.toList.all h.validFile ∧
  ∃ s, Executes h (State.start h) ops s ∧ s.pending = false ∧ s.finish = m

/-- Validate a whole program. No successful prefix is returned after a fault. -/
def run (h : Header) (ops : List Op) : Except Fault Matrix := do
  if !h.valid then throw .parameters
  if !h.files.toList.all h.validFile then throw .badFile
  let s ← ops.foldlM (step h) (State.start h)
  if s.pending then .error .unterminated else .ok s.finish

end Silmaril.Dwarf.Line
