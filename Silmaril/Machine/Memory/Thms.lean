module

public import Silmaril.Machine.Memory.Defs
import Silmaril.Proofs.Machine.Memory.Laws

/-! # Laws of `Memory.determinize` and the `Memory.point` / `Memory.ofPoint` round trips

`Memory.determinize` keeps exactly the singleton cells of a point: a singleton `{byte}`
reads `some byte`, while holes and ambiguous cells read `none`. On deterministic points it
inverts `Memory.point`, and `Memory.ofPoint` is that inverse.

`Memory.ofReader` and `Memory.readByte?` are the reader seam: they are mutually inverse, a
memory is determined by its reads, and a byte is possible at an address exactly when it is
the byte read there (the graph of the reader). -/

@[expose] public section
namespace Silmaril.Machine

open Silmaril.PossibleString

/-- A singleton cell is preserved. -/
theorem Memory.determinize_apply_of_eq_singleton {p : Point UInt8} {address : Nat}
    {byte : UInt8} (h : p address = {byte}) : Memory.determinize p address = some byte :=
  Proofs.Machine.Memory.determinize_apply_of_eq_singleton h

theorem Memory.determinize_apply_eq_some_iff {p : Point UInt8} {address : Nat} {byte : UInt8} :
    Memory.determinize p address = some byte ↔ p address = {byte} :=
  Proofs.Machine.Memory.determinize_apply_eq_some_iff

theorem Memory.determinize_apply_eq_none_iff {p : Point UInt8} {address : Nat} :
    Memory.determinize p address = none ↔ ¬ ∃ byte, p address = {byte} :=
  Proofs.Machine.Memory.determinize_apply_eq_none_iff

/-- An ambiguous cell is dropped. -/
theorem Memory.determinize_apply_of_not_subsingleton {p : Point UInt8} {address : Nat}
    (h : ¬ (p address).Subsingleton) : Memory.determinize p address = none :=
  Proofs.Machine.Memory.determinize_apply_of_not_subsingleton h

/-- A hole stays a hole. -/
theorem Memory.determinize_apply_of_eq_empty {p : Point UInt8} {address : Nat}
    (h : p address = ∅) : Memory.determinize p address = none :=
  Proofs.Machine.Memory.determinize_apply_of_eq_empty h

@[simp] theorem Memory.determinize_point (m : Memory) : Memory.determinize m.point = m :=
  Proofs.Machine.Memory.determinize_point m

theorem Memory.point_determinize_of_deterministic {p : Point UInt8} (hp : Deterministic p) :
    (Memory.determinize p).point = p :=
  Proofs.Machine.Memory.point_determinize_of_deterministic hp

theorem Memory.ofPoint_eq_determinize (p : Point UInt8) (hp : Deterministic p) :
    Memory.ofPoint p hp = Memory.determinize p := rfl

@[simp] theorem Memory.ofPoint_point (m : Memory) (hp : Deterministic m.point) :
    Memory.ofPoint m.point hp = m :=
  Memory.determinize_point m

@[simp] theorem Memory.point_ofPoint (p : Point UInt8) (hp : Deterministic p) :
    (Memory.ofPoint p hp).point = p :=
  Memory.point_determinize_of_deterministic hp

/-! ## Reader seam -/

@[simp] theorem Memory.readByte?_ofReader (read : Nat → Option UInt8) (address : Nat) :
    (Memory.ofReader read).readByte? address = read address := rfl

@[simp] theorem Memory.ofReader_readByte? (m : Memory) : Memory.ofReader m.readByte? = m := rfl

/-- Memories with the same reads are equal. -/
theorem Memory.ext_readByte? {m m' : Memory}
    (h : ∀ address, m.readByte? address = m'.readByte? address) : m = m' :=
  funext h

/-- The possible bytes at an address are the graph of the reader there. -/
@[simp] theorem Memory.mem_point_iff_readByte? (m : Memory) (address : Nat) (byte : UInt8) :
    byte ∈ m.point address ↔ m.readByte? address = some byte := by
  cases h : m address <;> simp [Memory.point, Memory.readByte?, h, eq_comm]

theorem Memory.mem_point_ofReader (read : Nat → Option UInt8) (address : Nat) (byte : UInt8) :
    byte ∈ (Memory.ofReader read).point address ↔ read address = some byte := by
  simp

example : (Memory.ofReader fun address => if address = 3 then some 7 else none).readByte? 3 =
    some 7 := rfl

/-! ## Byte bridge from cell maps -/

theorem _root_.Silmaril.CellMap.determinize_eq (c : Silmaril.ByteCells) :
    c.determinize = Memory.ofReader c.determinizeReader := rfl

/-- The compatibility name is the byte bridge. -/
theorem Memory.determinize_eq_cellMap_determinize (p : Point UInt8) :
    Memory.determinize p = Silmaril.CellMap.determinize p := rfl

end Silmaril.Machine
