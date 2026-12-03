module

public import Silmaril.Machine.Memory.Defs
import Silmaril.Proofs.Machine.Memory.Laws

/-! # Laws of `Memory.determinize` and the `Memory.point` / `Memory.ofPoint` round trips

`Memory.determinize` keeps exactly the singleton cells of a point: a singleton `{byte}`
reads `some byte`, while holes and ambiguous cells read `none`. On deterministic points it
inverts `Memory.point`, and `Memory.ofPoint` is that inverse. -/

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

end Silmaril.Machine
