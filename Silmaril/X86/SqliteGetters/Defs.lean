module

public import Silmaril.X86.BufferLeaf.Defs
public import Silmaril.X86.PureLeaf.Contract.Defs

/-! Read-only SysV getters in the pinned SQLite 3.54.1 ELF profiles. -/

@[expose] public section

namespace Silmaril.X86.SqliteGetters

open Ext (HoldsLE Loaded Mem logicFlagsN)
open BufferLeaf (ReturnsWithAccesses)
open MemEvent (Event)

/-- ELF virtual address and entire static symbol extent. RIP starts at byte zero. -/
structure Body where
  address : Nat
  bytes : List Byte

def atBias (bias : Word) (address : Nat) : Word := bias + BitVec.ofNat 64 address

/-- The whole body is executable at the declared placement in lower-canonical memory. -/
structure Mapped (body : Body) (bias : Word) (m : MState) : Prop where
  fits : bias.toNat + body.address + body.bytes.length ≤ 2 ^ 47
  rip : m.core.rip = atBias bias body.address
  loaded : Loaded m.memory (atBias bias body.address) body.bytes

/-- A statically checked instruction within the complete symbol bytes. -/
structure At (body : Body) (offset length : Nat) (instr : Ext.Instr) : Prop where
  fits : offset + length ≤ body.bytes.length
  decoded : Ext.decode ((body.bytes.drop offset).take length) = some (instr, length)

inductive Guard where
  | dbHandle
  | strErrcode

def Guard.offset : Guard → Nat
  | .dbHandle => 0
  | .strErrcode => 28

def Guard.width : Guard → Nat
  | .dbHandle => 8
  | .strErrcode => 1

def Guard.result (g : Guard) (arg field : Word) : Word :=
  if arg = 0 then match g with
    | .dbHandle => 0
    | .strErrcode => 7
  else match g with
    | .dbHandle => field
    | .strErrcode => (field.setWidth 8).setWidth 64

def Guard.loadOp : Guard → Ext.Instr
  | .dbHandle => .load .q .rax (Mem.ofReg .rdi none 0)
  | .strErrcode => .movx false .d .b .rax (.mem (Mem.ofReg .rdi none 28))

def Guard.nullOp : Guard → Ext.Instr
  | .dbHandle => .alu .d .xor (.reg .rax) .rax
  | .strErrcode => .movI32 .rax 7

def Guard.loadLength : Guard → Nat
  | .dbHandle => 3
  | .strErrcode => 4

def Guard.nullLength : Guard → Nat
  | .dbHandle => 2
  | .strErrcode => 5

/-- Null takes the JE edge; its destination can differ across ELF layouts. -/
structure GuardEncoding (g : Guard) (body : Body) (rel : BitVec 8) (nullOffset : Nat) : Prop where
  test : At body 0 3 (.test .q (.reg .rdi) .rdi)
  branch : At body 3 2 (.jcc8 .e rel)
  target : 5#64 + rel.signExtend 64 = BitVec.ofNat 64 nullOffset
  load : At body 5 g.loadLength g.loadOp
  loadRet : At body (5 + g.loadLength) 1 .ret
  nullValue : At body nullOffset g.nullLength g.nullOp
  nullRet : At body (nullOffset + g.nullLength) 1 .ret

/-- There is no field premise on the null path. On the other path the address
is nonwrapping and the complete little-endian span is readable and backed.
Aliasing with code, return slot or other objects is allowed by the model
when all the entry facts hold simultaneously. Returned pointers are values. -/
def Guard.Readable (g : Guard) (m : MState) (field : Word) : Prop :=
  let arg := m.core.read .rdi
  arg ≠ 0 → arg.toNat + g.offset + g.width ≤ 2 ^ 47 ∧
    HoldsLE m.memory (arg.toNat + g.offset) g.width field

def Guard.flags (g : Guard) (arg : Word) : Flags := match g with
  | .dbHandle => if arg = 0 then logicFlagsN (0#32) else logicFlagsN arg
  | .strErrcode => logicFlagsN arg

def returnRead (m : MState) : Event := ⟨.load, (m.core.read .rsp).toNat, 8, false⟩

def Guard.accesses (g : Guard) (m : MState) : List Event :=
  let arg := m.core.read .rdi
  if arg = 0 then [returnRead m]
  else [⟨.load, arg.toNat + g.offset, g.width, false⟩, returnRead m]

/-- All GPRs except RAX and RSP, FS base, and the entire memory are framed.
RSP advances by eight and RIP is the return address. -/
def Final (m : MState) (exit value : Word) (flags : Flags) : MState :=
  ⟨{ BufferLeaf.returnCore m exit .rax value with flags := flags }, m.memory⟩

def GuardCorrect (g : Guard) (body : Body) : Prop :=
  ∀ {bias m exit field}, Mapped body bias m → PureLeaf.CallReady m exit → g.Readable m field →
    let arg := m.core.read .rdi
    ReturnsWithAccesses exit m (Final m exit (g.result arg field) (g.flags arg)) (g.accesses m)

/-- The pager getter forms the address of the eight-byte pointer member.
A caller using it as C provides a live Pager and provenance for that member.
This machine domain only needs a non-null base and a lower-canonical span. -/
def PagerCorrect (member : Nat) (body : Body) : Prop :=
  ∀ {bias m exit}, Mapped body bias m → PureLeaf.CallReady m exit →
    (m.core.read .rdi) ≠ 0 → (m.core.read .rdi).toNat + member + 8 ≤ 2 ^ 47 →
    ReturnsWithAccesses exit m
      (Final m exit (atBias (m.core.read .rdi) member) m.core.flags) [returnRead m]

/-- A file-backed, NUL-terminated image string at the same bias as the code. -/
def ImageString (m : MState) (bias : Word) (address : Nat) (bytes : List Byte) : Prop :=
  bias.toNat + address + bytes.length ≤ 2 ^ 47 ∧
    m.memory.readBytes (bias.toNat + address) bytes.length = some bytes

/-- LEA returns the pointer to the checked source ID without reading the string. -/
def SourceIdCorrect (address : Nat) (bytes : List Byte) (body : Body) : Prop :=
  ∀ {bias m exit}, Mapped body bias m → PureLeaf.CallReady m exit →
    ImageString m bias address bytes →
    ReturnsWithAccesses exit m (Final m exit (atBias bias address) m.core.flags) [returnRead m]

/-- Runtime loader premise for the pinned `R_X86_64_GLOB_DAT sqlite3_version`.
The slot is readable, backed, and resolved to this image's definition. -/
def GotBound (m : MState) (bias : Word) (slot address : Nat) : Prop :=
  bias.toNat + slot + 8 ≤ 2 ^ 47 ∧
    HoldsLE m.memory (bias.toNat + slot) 8 (atBias bias address)

/-- The data trace includes the exact relocation slot, then the RET load.
The returned string is available in the caller's unchanged memory. -/
def LibversionCorrect (slot address : Nat) (bytes : List Byte) (body : Body) : Prop :=
  ∀ {bias m exit}, Mapped body bias m → PureLeaf.CallReady m exit →
    GotBound m bias slot address → ImageString m bias address bytes →
    ReturnsWithAccesses exit m (Final m exit (atBias bias address) m.core.flags)
      [⟨.load, bias.toNat + slot, 8, false⟩, returnRead m]

end Silmaril.X86.SqliteGetters
