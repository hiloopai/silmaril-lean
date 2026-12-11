module

public import Silmaril.Machine.Ghidra.Varint.Codec.Memory

/-! Arithmetic specifications for short SQLite varints. Only the caller-facing
memory model is shared with the interpreter. -/

@[expose] public section

namespace Silmaril.Machine.Ghidra.Varint.Short

open Codec

/-- The backing array contains the whole access. Its bytes may be uninitialized. -/
def backed (s : State) (addr size : Nat) : Prop :=
  s.base ≤ addr ∧ addr + size ≤ s.base + s.bytes.size

/-- Read a byte of the initial array without appending an event. -/
def byteAt? (s : State) (addr : Nat) : Option UInt8 :=
  if s.base ≤ addr then s.bytes[addr - s.base]?.join else none

/-- Exclude only a pair of initialized continuation bytes. This admits
noncanonical encodings, truncated inputs and uninitialized reads. -/
def shortInput (s : State) (l : Layout) : Prop :=
  ∀ a b, byteAt? s l.buffer = some a → byteAt? s (l.buffer + 1) = some b →
    a.toNat < 128 ∨ b.toNat < 128

/-- Number of bytes in the canonical encoding on the domain `x.toNat < 16384`. -/
def width (x : UInt64) : UInt64 := if x.toNat < 128 then 1 else 2

/-- Encode a short word. For two bytes the low digit is stored first. -/
def putSpec (x : UInt64) (s : State) (l : Layout) : Except Fault (UInt64 × State) := do
  unless l.valid do throw .badLayout
  if x.toNat < 128 then
    let t ← store l s l.buffer 1 x.toNat
    return (1, t)
  else
    let t ← store l s (l.buffer + 1) 1 (x.toNat % 128)
    let u ← store l t l.buffer 1 (128 + x.toNat / 128)
    return (2, u)

/-- Decode on `shortInput`. Even an overlong pair consumes two bytes. -/
def getSpec (s : State) (l : Layout) : Except Fault (UInt64 × State) := do
  unless l.valid do throw .badLayout
  let (a, t) ← load l s l.buffer
  if a < 128 then
    let u ← store l t l.result 8 a
    return (1, u)
  else
    let (b, u) ← load l t (l.buffer + 1)
    let v ← store l u l.result 8 ((a - 128) * 128 + b)
    return (2, v)

end Silmaril.Machine.Ghidra.Varint.Short
