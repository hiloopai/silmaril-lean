module

import Silmaril.X86.ABI.Contract.Machine.Thms
import Silmaril.Machine.LittleEndian
meta import Silmaril.X86.ABI.Contract.Machine.Defs

/-!
# Regression examples for the ABI interface

A synthetic call takes an address in RDI and up to eight bytes in RSI.
RAX reports how many bytes were stored. It may return a short count and
overwrite RDI. The output location still comes from the entry context.
-/

namespace Silmaril.X86.ABI.Examples

open Silmaril.Process (Memory)
open Silmaril.Machine.LittleEndian (encodeWords)

def al : RegRange gprWidth := ⟨.rax, ⟨0, 8, by decide⟩⟩
def ah : RegRange gprWidth := ⟨.rax, ⟨8, 8, by decide⟩⟩
def eax : RegRange gprWidth := ⟨.rax, ⟨0, 32, by decide⟩⟩

example : eax.Overlaps ah ∧ ¬ al.Overlaps ah := by decide
example : ¬ eax.Overlaps (.gpr .rbx) := by decide
example : RegRange.mk? gprWidth .rax 63 2 = none := by decide
example : (ByteRange.mk? (2 ^ 64 - 1) 1).isSome := by decide
example : ByteRange.mk? (2 ^ 64 - 1) 2 = none := by decide
example : ByteRange.mk? (2 ^ 64) 0 = none := by decide

def first : ByteRange := ⟨100, 1, by decide⟩
def second : ByteRange := ⟨101, 1, by decide⟩
def hole : ByteRange := ⟨101, 0, by decide⟩
def pair : ByteRange := ⟨100, 2, by decide⟩
def incomplete : Footprint gprWidth := ⟨.empty, (Ranges.exact [first]).append .unknown⟩

example : ¬ hole.Overlaps pair := by decide
example : incomplete.overlapsMem first = some true := by decide
example : incomplete.overlapsMem second = none := by decide
example : incomplete.overlapsReg eax = some false := by decide
example : (Footprint.empty (width := gprWidth)).overlapsMem first = some false := by decide
example : (Ranges.ofOption (ByteRange.mk? (2 ^ 64 - 1) 2)).complete = false := by decide

def regCall : Contract Nat State State gprWidth where
  Context _ := Word
  Arguments n := BitVec (8 * n)
  ReturnValue n := Fin (n + 1)
  Field _ := Unit
  pre n b addr x := n ≤ 8 ∧ b.read .rdi = addr ∧ (b.read .rsi).setWidth (8 * n) = x
  post _ _ _ _ a y := (a.read .rax).toNat = y.val
  inputs n _ _ q :=
    match q.direction, q.role with
    | .read, .address => ⟨.exact [.gpr .rdi], .unknown⟩
    | .read, .value => ⟨.ofOption (RegRange.mk? gprWidth .rsi 0 (8 * n)), .unknown⟩
    | _, _ => ⟨.empty, .unknown⟩
  outputs _ _ _ _ q :=
    match q.direction, q.role with
    | .write, .value => ⟨.exact [.gpr .rax], .unknown⟩
    | _, _ => ⟨.empty, .unknown⟩

def memCall : regCall.onMachine.Enrichment where
  Input _ _ := Unit
  Output _ _ := MemoryValue (List Byte)
  pre _ _ _ _ := True
  post _ b addr x a y :=
    y.2.range.base = addr.toNat ∧ y.2.range.size = y.1.val ∧
    y.2.value = some ((encodeWords [x.1.setWidth 64]).take y.1.val) ∧
    y.2.Written Eq b.memory a.memory
  inputs _ _ _ _ := .empty
  outputs _ _ _ y q :=
    match q.direction, q.role with
    | .write, .pointee => .exact [y.2.range]
    | _, _ => .empty

def full := regCall.onMachine.enrich memCall

def project : full.Projection regCall.registerQueries :=
  (regCall.registerQueries.comapProjection MState.core MState.core).comp
    (regCall.onMachine.forget memCall)

example {n : Nat} {b a : MState} (h : full.Step n b a) :
    regCall.Step n b.core a.core := project.step h

def args : full.Arguments 2 := ⟨0xabcd#16, ()⟩
def result : full.ReturnValue 2 := ⟨⟨1, by decide⟩, first, some [0xcd#8]⟩
def query (phase : Phase) (dir : Direction) (role : Role) : Footprint gprWidth :=
  full.locations 2 100#64 args result phase ⟨(), dir, role⟩

example : (query .before .read .address).overlapsReg (.gpr .rdi) = some true := by decide
example : (query .before .read .address).overlapsMem first = some false := by decide
example : (query .after .write .pointee).overlapsMem first = some true := by decide
example : (query .after .write .pointee).overlapsMem second = some false := by decide
example : (query .after .read .pointee).overlapsMem first = some false := by decide

def entry : State :=
  let s : State := ⟨fun _ => 0, 0, ⟨none, none, none, none, none, none⟩, 0⟩
  (s.write .rdi 100).write .rsi 0xabcd

def exitState := (entry.write .rdi 0).write .rax 1

example (b a : Memory) (h : b.writeBytes 100 [0xcd#8] = some a) :
    full.Holds 2 ⟨entry, b⟩ 100#64 args ⟨exitState, a⟩ result := by
  refine ⟨⟨⟨by decide, rfl, rfl⟩, trivial⟩, rfl, rfl, rfl, rfl, ?_⟩
  exact (MemoryValue.written_of_writeBytes (v := result.2) rfl h
    (fun _ hx => (Option.some.inj hx).symm)).1

/-! Execute the access checks on a mapped, initially unbacked span. -/

def mapping (readable : Bool) : Memory :=
  ⟨[⟨100, 2, ⟨readable, true, false⟩⟩], ∅⟩

def observe (readable : Bool) : Option (MemoryValue (List Byte)) := do
  let b := mapping readable
  let a ← b.writeBytes 100 [0xcd#8]
  MemoryValue.output? some b a first

def load (readable : Bool) (decode : List Byte → Option Byte) : Option (MemoryValue Byte) := do
  let a ← (mapping readable).writeBytes 100 [0xcd#8]
  MemoryValue.load? decode a first

#guard observe false = some ⟨first, some [0xcd#8]⟩
#guard load false List.head? = none
#guard load true List.head? = some ⟨first, some 0xcd#8⟩
#guard load true (fun _ => none) = some ⟨first, none⟩
#guard MemoryValue.load? List.head? (mapping true) second = none
#guard (ah.read (entry.write .rax 0xabcd)).toNat = 0xab

/-! An ambiguous representation cannot supply two different entry witnesses. -/

def echo : Contract Unit Bool Unit gprWidth where
  Context _ := Unit
  Arguments _ := Bool
  ReturnValue _ := Bool
  Field _ := Unit
  pre _ b _ x := b = x
  post _ b _ _ _ y := b = y
  inputs _ _ _ _ := .unknown
  outputs _ _ _ _ _ := .unknown

def ambiguous := echo.via (fun (_ : Unit) _ => True) (fun (_ : Unit) _ => True)

example : ambiguous.Relates () () true () true := ⟨(true, ()), ⟨trivial, rfl⟩, (), trivial, rfl⟩

example : ¬ ambiguous.Relates () () true () false := by
  rintro ⟨⟨b, _⟩, ⟨_, hx⟩, _, _, hy⟩
  exact Bool.noConfusion (hx.symm.trans hy)

example : ¬ ambiguous.Dispatch (fun _ => none) () () :=
  ambiguous.dispatch_none rfl

end Silmaril.X86.ABI.Examples
