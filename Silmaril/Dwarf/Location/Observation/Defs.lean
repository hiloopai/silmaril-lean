module

public import Silmaril.Dwarf.Location.Expression.Defs
public import Silmaril.Dwarf.Wire.Defs

/-!
# Local locations and independent observations

An address, a register number and a computed value have different meanings even
when their numbers coincide. No description grants access to memory.
-/

@[expose] public section

namespace Silmaril.Dwarf.Location

/-- One simple location. An empty description records unavailability. -/
inductive Simple where
  | absent
  | memory (addr : Expr .generic)
  | register (reg : Nat)
  | value {ty : Ty} (expr : Expr ty)
  | implicit (bytes : List UInt8)

structure Piece where
  source : Simple
  bits : Nat
  offset : Nat := 0

inductive Description where
  | whole (source : Simple)
  | composite (pieces : List Piece)

/-- Physical location or implicit value. Pieces can also be unavailable individually. -/
inductive Place where
  | absent
  | memory (addr : Nat)
  | register (reg : Nat)
  | value
  deriving Repr, DecidableEq

structure Slice where
  place : Place
  bits : Nat
  offset : Nat
  deriving Repr, DecidableEq

/-- Keep available parts even when the whole value cannot be reconstructed. -/
structure Part where
  slice : Slice
  value : Option Nat
  deriving Repr, DecidableEq

def littleValue (bytes : List UInt8) : Nat :=
  Wire.decode .little bytes

/-- A profile limit on object sizes, independent of the address width. -/
def maxBits : Nat := 4096

/-- Bit offsets count from the least significant bit. In memory, skip whole
bytes before reading. An inaccessible byte is an error even in a partial object. -/
def Piece.read (p : Piece) (m : Machine) (fb : Option Nat) : Except Fault Part := do
  if p.bits == 0 || p.bits > maxBits then throw .invalidWidth
  let part (place : Place) (x shift : Nat) : Part :=
    ⟨⟨place, p.bits, p.offset⟩, some ((x >>> shift) % 2 ^ p.bits)⟩
  match p.source with
  | .absent => return ⟨⟨.absent, p.bits, p.offset⟩, none⟩
  | .memory e =>
    let a ← e.eval m fb
    let shift := p.offset % 8
    let x ← m.load (a + p.offset / 8) ((shift + p.bits + 7) / 8)
    return part (.memory a) x shift
  | .register r =>
    if p.offset + p.bits > m.size.bits then throw .invalidWidth
    return part (.register r) (← m.register r) p.offset
  | .value (ty := ty) e =>
    if p.offset + p.bits > (ty.size m.size).bits then throw .invalidWidth
    return part .value (← e.eval m fb) p.offset
  | .implicit bs =>
    if p.offset + p.bits > 8 * bs.length then throw .invalidWidth
    let shift := p.offset % 8
    let slice := (bs.drop (p.offset / 8)).take ((shift + p.bits + 7) / 8)
    return part .value (littleValue slice) shift

/-- Read exactly the requested number of object bits in increasing object order. -/
def Description.read (d : Description) (m : Machine) (fb : Option Nat)
    (bits : Nat) : Except Fault (List Part) := do
  match d with
  | .whole source => return [← (Piece.mk source bits 0).read m fb]
  | .composite ps =>
    if bits == 0 || bits > maxBits || (ps.map Piece.bits).sum != bits then
      throw .invalidWidth
    ps.mapM (fun p => p.read m fb)

/-- The first piece contains the low bits on this target. A hole poisons the whole value. -/
def assemble : List Part → Option Nat
  | [] => some 0
  | p :: ps => do
    return (← p.value) + 2 ^ p.slice.bits * (← assemble ps)

/-- DW_AT_frame_base denotes the address itself, or the contents of a named
register. No implicit final load is performed. Recursive fbreg fails. -/
def Description.frameBase (d : Description) (m : Machine) : Except Fault Nat :=
  match d with
  | .whole (.memory e) => e.eval m none
  | .whole (.register r) => m.register r
  | _ => .error .invalidFrame

/-- Supplied from the source/IR and allocation model, never computed from the
description being checked. Omit layout only for a value-only comparison. -/
structure Expected where
  bits : Nat
  value : Nat
  layout : Option (List Slice) := none
  deriving Repr, DecidableEq

def Expected.Matches (expected : Expected) (parts : List Part) : Prop :=
  assemble parts = some expected.value ∧
    (expected.layout = none ∨ expected.layout = some (parts.map Part.slice))
  deriving Decidable

/-- Local correspondence at a single independent machine snapshot. -/
def LocalTrue (d : Description) (m : Machine) (fb : Option Nat) (e : Expected) : Prop :=
  ∃ parts, d.read m fb e.bits = .ok parts ∧ e.Matches parts

/-- Unavailable values and disagreements give false. Missing inputs preserve their fault. -/
def verify (d : Description) (m : Machine) (fb : Option Nat)
    (e : Expected) : Except Fault Bool := do
  return decide (e.Matches (← d.read m fb e.bits))

/-- Joint truth requires agreement with an independent frame address as well. -/
def FrameLocalTrue (frame localDesc : Description) (m : Machine) (base : Nat)
    (e : Expected) : Prop :=
  frame.frameBase m = .ok base ∧ LocalTrue localDesc m (some base) e

def verifyFrameLocal (frame localDesc : Description) (m : Machine) (base : Nat)
    (e : Expected) : Except Fault Bool := do
  let actual ← frame.frameBase m
  if actual != base then return false
  verify localDesc m (some actual) e

/-- A frame-relative spill. -/
def frameSlot (offset : Int) : Description := .whole (.memory (.frame offset))

end Silmaril.Dwarf.Location
