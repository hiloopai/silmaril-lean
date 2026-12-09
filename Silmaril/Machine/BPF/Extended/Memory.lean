module

public import Silmaril.Machine.BPF.Extended.Word

/-! Partial, byte-addressed memory. Access checks precede updates.
A successful update is one functional replacement of a whole span. -/

@[expose] public section
namespace Silmaril.Machine.BPF.Extended
open ISA

inductive UB where
  | badPC | uninitializedReg (reg : Reg) | unreadable | unwritable
  | addressOverflow | misaligned | callDepth | external
  deriving DecidableEq, Repr

inductive Reject where
  | encoding | register (reg : Reg) | movsxWidth | relocation | external
  deriving DecidableEq, Repr

inductive Fault where
  | ub (reason : UB)
  | rejected (reason : Reject)
  deriving DecidableEq, Repr

abbrev Check := Except Fault

inductive Cell where
  | unmapped | uninit | ro (value : Byte) | rw (value : Byte)
  deriving DecidableEq, Repr

def Cell.byte? : Cell → Option Byte
  | .ro b | .rw b => some b
  | _ => none

def Cell.writable : Cell → Bool
  | .uninit | .rw _ => true
  | _ => false

abbrev Memory := Nat → Cell

def Memory.empty : Memory := fun _ => .unmapped

/-- Observation for bridges to partial byte readers. -/
def Memory.readByte? (m : Memory) (a : Nat) : Option UInt8 :=
  ((m a).byte?).map UInt8.ofBitVec

def Memory.replace (m : Memory) (start count : Nat) (f : Nat → Cell) : Memory :=
  fun a => if start ≤ a ∧ a < start + count then f (a - start) else m a

def readWord (order : Endian) (count : Nat) (get : Nat → Option Byte) : Option Word :=
  (List.range count).foldlM (fun acc i => do
    let b ← get i
    return acc ||| (b.setWidth 64 <<< (8 * lane order count i))) 0

/-- Effective addresses wrap as words. A multi-byte span itself must not wrap. -/
def checkSpan (aligned : Bool) (size : Size) (addr : Word) : Check Unit := do
  if addr.toNat + bytes size > 2^64 then throw (.ub .addressOverflow)
  if aligned && addr.toNat % bytes size != 0 then throw (.ub .misaligned)

def Memory.load (m : Memory) (order : Endian) (aligned : Bool) (size : Size)
    (addr : Word) : Check Word := do
  checkSpan aligned size addr
  match readWord order (bytes size) (fun i => (m (addr.toNat + i)).byte?) with
  | some x => return x
  | none => throw (.ub .unreadable)

def Memory.store (m : Memory) (order : Endian) (aligned : Bool) (size : Size)
    (addr value : Word) : Check Memory := do
  checkSpan aligned size addr
  let count := bytes size
  if !(List.range count).all (fun i => (m (addr.toNat + i)).writable) then
    throw (.ub .unwritable)
  return m.replace addr.toNat count (fun i => .rw (byteAt value (lane order count i)))

/-- The VM reserves eight disjoint 512-byte slots, numbered from zero. -/
def frameSize : Nat := 512
def maxFrames : Nat := 8
def frameBase (depth : Nat) : Nat := 2^32 + depth * frameSize
def framePointer (depth : Nat) : Word := .ofNat 64 (frameBase depth + frameSize)

def Memory.frame (m : Memory) (depth : Nat) (cell : Cell) : Memory :=
  m.replace (frameBase depth) frameSize (fun _ => cell)

end Silmaril.Machine.BPF.Extended
