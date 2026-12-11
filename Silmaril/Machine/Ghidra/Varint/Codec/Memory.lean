module

/-! Caller-visible memory for the SQLite codec. Addresses and payloads are
unsigned. A successful data access appends one event, even for a wide store. -/

@[expose] public section

namespace Silmaril.Machine.Ghidra.Varint.Codec

inductive Kind where
  | load | store
  deriving DecidableEq, Repr

inductive Tag where
  | buffer | result | scratch
  deriving DecidableEq, Repr

structure Event where
  kind : Kind
  tag : Tag
  addr : Nat
  size : Nat
  value : Nat
  deriving DecidableEq, Repr

/-- Only the first diagnostic is observable on failure. -/
inductive Fault where
  | badLayout
  | bounds (kind : Kind) (addr size : Nat)
  | uninitialized (addr : Nat)
  | badWidth | badOperand | undefinedTemp | unsupported | badPC | exhausted | profileMismatch
  deriving DecidableEq, Repr

structure Layout where
  buffer : Nat := 16
  result : Nat := 32
  rsp : Nat := 64
  deriving DecidableEq, Repr

def Layout.scratch (l : Layout) : Nat := l.rsp - 10

def disjoint (a n b m : Nat) : Bool := a + n ≤ b || b + m ≤ a

/-- The ten-byte red-zone array and the eight bytes of caller linkage are
reserved together. The byte array in State may back only part of a layout. -/
def Layout.valid (l : Layout) : Bool :=
  l.buffer + 9 ≤ 2^64 && l.result + 8 ≤ 2^64 && 10 ≤ l.rsp && l.rsp + 8 ≤ 2^64 &&
  disjoint l.buffer 9 l.result 8 && disjoint l.buffer 9 l.scratch 18 &&
  disjoint l.result 8 l.scratch 18

/-- Indexed from `base`. An absent byte within the array is uninitialized. -/
structure State where
  base : Nat := 0
  bytes : Array (Option UInt8) := Array.replicate 80 none
  events : Array Event := #[]
  deriving DecidableEq, Repr

/-- Check the entire access before observing or modifying any bytes. -/
def region (l : Layout) (s : State) (kind : Kind) (addr size : Nat) : Except Fault Tag := do
  let fault := Fault.bounds kind addr size
  unless s.base ≤ addr && addr + size ≤ s.base + s.bytes.size do throw fault
  if l.buffer ≤ addr && addr + size ≤ l.buffer + 9 then return .buffer
  if l.result ≤ addr && addr + size ≤ l.result + 8 then return .result
  if l.scratch ≤ addr && addr + size ≤ l.rsp then return .scratch
  throw fault

/-- All data loads in the fixture are byte loads. -/
def load (l : Layout) (s : State) (addr : Nat) : Except Fault (Nat × State) := do
  let tag ← region l s .load addr 1
  let some byte := s.bytes[addr - s.base]?.join | throw (.uninitialized addr)
  let e := Event.mk .load tag addr 1 byte.toNat
  return (byte.toNat, { s with events := s.events.push e })

/-- Store one byte or a complete little-endian word. -/
def store (l : Layout) (s : State) (addr size value : Nat) : Except Fault State := do
  unless size == 1 || size == 8 do throw .badWidth
  let tag ← region l s .store addr size
  let bytes := (List.range size).foldl (fun acc i =>
    acc.setIfInBounds (addr - s.base + i) (some (value / 256^i).toUInt8)) s.bytes
  let e := Event.mk .store tag addr size (value % 256^size)
  return { s with bytes, events := s.events.push e }

end Silmaril.Machine.Ghidra.Varint.Codec
