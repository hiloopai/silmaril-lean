module

/-! # Resident Forth code and stacks in one private Wasm memory32 -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine

abbrev Cell := BitVec 32

/-- Raw opcode and immediate, preserving unsupported opcodes for diagnosis. -/
abbrev InstrPair := Cell × Cell

/-- Memory32 holds 2²⁸ sixteen-byte records. Record zero is the header. -/
def maxSlots : Cell := 0x0fffffff

structure Bounds where
  code : Cell
  data : Cell
  returns : Cell
  deriving DecidableEq, Repr

def Bounds.valid (b : Bounds) : Prop :=
  b.code ≤ maxSlots ∧ b.data ≤ maxSlots ∧ b.returns ≤ maxSlots

/-- Allow growth up to the memory32 address-space limit. -/
def Bounds.growing : Bounds := ⟨maxSlots, maxSlots, maxSlots⟩

inductive Header
  | pc | sp | rp | len
  deriving DecidableEq, Repr

def Header.offset : Header → Nat
  | .pc => 0
  | .sp => 4
  | .rp => 8
  | .len => 12

inductive Lane
  | op | imm | data | ret
  deriving DecidableEq, Repr

def Lane.offset : Lane → Nat
  | .op => 0
  | .imm => 4
  | .data => 8
  | .ret => 12

inductive Loc
  | hdr (h : Header)
  | slot (l : Lane) (i : Cell)
  deriving DecidableEq, Repr

/-- Natural addresses are checked before lowering to i32. -/
def Loc.address : Loc → Nat
  | .hdr h => h.offset
  | .slot l i => 16 * (i.toNat + 1) + l.offset

def Loc.fits (loc : Loc) (pages : Nat) : Prop := loc.address + 4 ≤ pages * 65536

abbrev Image := Loc → Cell

def Image.put (im : Image) (loc : Loc) (v : Cell) : Image :=
  fun q => if q = loc then v else im q

def Image.zero : Image := fun _ => 0

/-- Instruction addresses are absolute slot indices. A call saves the next
instruction address. A return at depth zero ends execution. -/
inductive Op
  | halt | lit | dup | drop | swap | over | add | sub | mul | eq | lt
  | jump | jz | call | ret | builtin | div | mod | and | or | xor | rot
  | zeroEq | nip | tuck | twoDup | twoDrop
  deriving DecidableEq, Repr

def Op.tag : Op → Cell
  | .halt => 0 | .lit => 1 | .dup => 2 | .drop => 3 | .swap => 4 | .over => 5
  | .add => 6 | .sub => 7 | .mul => 8 | .eq => 9 | .lt => 10
  | .jump => 11 | .jz => 12 | .call => 13 | .ret => 14 | .builtin => 15
  | .div => 16 | .mod => 17 | .and => 18 | .or => 19 | .xor => 20 | .rot => 21
  -- Tag 22 remains invalid.
  | .zeroEq => 23 | .nip => 24 | .tuck => 25 | .twoDup => 26 | .twoDrop => 27

def Op.all : List Op :=
  [.halt, .lit, .dup, .drop, .swap, .over, .add, .sub, .mul, .eq, .lt,
   .jump, .jz, .call, .ret, .builtin, .div, .mod, .and, .or, .xor, .rot,
   .zeroEq, .nip, .tuck, .twoDup, .twoDrop]

def Op.decode (c : Cell) : Option Op := Op.all.find? (fun o => o.tag == c)

inductive Status
  | ok | halt | badPC | badOp | underflow | dataLimit | returnLimit | codeLimit
  | allocation | unavailable | divZero | divOverflow
  deriving DecidableEq, Repr

/-- Status is a signed i32. Zero also means a fuel-limited run may resume. -/
def Status.code : Status → Cell
  | .ok => 0 | .halt => 1 | .badPC => -1 | .badOp => -2 | .underflow => -3
  | .dataLimit => -4 | .returnLimit => -5 | .codeLimit => -6 | .allocation => -7
  | .unavailable => -8 | .divZero => -9 | .divOverflow => -10

end Silmaril.Wasm.Execution.ForthEngine
