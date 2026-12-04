module

public import Silmaril.Machine.Memory.Footprint
public import Silmaril.Prelude.PossibleString.Footprint.Interval
public import Silmaril.Process.Memory

/-!
# A permission-tagged single-region memory view

`Placed` keeps one canonical absolute span, its process permission tag, and a
partial byte memory.  The permission observation and the byte backing remain
separate pointwise views.

This file makes no policy, fault, hardware, or global mapping claim.
-/

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Process.Permission

open Silmaril
open Silmaril.Machine
open Silmaril.PossibleString
open Silmaril.PossibleString.Footprint

structure Placed where
  span : Span.Absolute
  nonempty : 0 < span.length
  permissions : Process.Permissions
  memory : Machine.Memory

namespace Placed

def scope (placed : Placed) : Footprint :=
  ofInterval (Interval.ofAbsolute placed.span)

instance (placed : Placed) : DecidablePred (fun address => address ∈ placed.scope) := by
  intro address
  change Decidable (address ∈ Interval.ofAbsolute placed.span)
  infer_instance

def restrictedMemory (placed : Placed) : Machine.Memory :=
  Machine.Memory.restrictScope placed.scope placed.memory

/-- The process permission tag is observed only inside this single span. -/
def permissionAt (placed : Placed) (address : Nat) : Option Process.Permissions :=
  if address ∈ placed.scope then some placed.permissions else none

theorem scope_mem_iff (placed : Placed) (address : Nat) :
    address ∈ placed.scope ↔ placed.span.start ≤ address ∧ address < placed.span.stop := by
  rfl

theorem restricted_footprint (placed : Placed) :
    placed.restrictedMemory.footprint = placed.scope.cells ∩ placed.memory.footprint := by
  change (ofSupport (Machine.Memory.restrictScope placed.scope placed.memory).point).cells = _
  rw [Machine.Memory.point_restrictScope, ofSupport_restrict]
  rfl

theorem permissionAt_of_mem (placed : Placed) {address : Nat}
    (inside : address ∈ placed.scope) :
    placed.permissionAt address = some placed.permissions := by
  simp [permissionAt, inside]

theorem permissionAt_of_not_mem (placed : Placed) {address : Nat}
    (outside : address ∉ placed.scope) :
    placed.permissionAt address = none := by
  simp [permissionAt, outside]

theorem permissionAt_allows (placed : Placed) {address : Nat} (inside : address ∈ placed.scope)
    (access : Process.Access) :
    (placed.permissionAt address).map (fun permissions => permissions.allows access) =
      some (placed.permissions.allows access) := by
  rw [placed.permissionAt_of_mem inside]
  rfl

def backed (placed : Placed) (address : Nat) : Prop :=
  address ∈ placed.memory.footprint

def restrictedRead (placed : Placed) (address : Nat) : Option UInt8 :=
  placed.restrictedMemory.readByte? address

example :
    let placed : Placed :=
      ⟨⟨4, 3⟩, by decide, ⟨false, false, false⟩,
        Machine.Memory.ofReader (fun address => if address = 4 then some 0x2A else none)⟩
    placed.permissions.allows .read = false ∧
      placed.backed 4 ∧ placed.permissionAt 4 = some placed.permissions ∧
      placed.restrictedRead 4 = some 0x2A := by
  simp [backed, restrictedRead, restrictedMemory, permissionAt, scope,
    Memory.mem_footprint, Machine.Memory.restrictScope,
    Machine.Memory.ofReader, Process.Permissions.allows, Span.Absolute.stop]

example :
    let placed : Placed :=
      ⟨⟨4, 3⟩, by decide, ⟨true, false, false⟩,
        Machine.Memory.ofReader (fun address => if address = 4 then some 0x2A else none)⟩
    placed.permissions.allows .read = true ∧
      placed.permissionAt 5 = some placed.permissions ∧
      placed.restrictedRead 5 = none := by
  simp [restrictedRead, restrictedMemory, permissionAt, scope,
    Machine.Memory.restrictScope, Machine.Memory.ofReader,
    Process.Permissions.allows, Span.Absolute.stop]

example :
    let placed : Placed :=
      ⟨⟨4, 3⟩, by decide, ⟨true, false, false⟩,
        Machine.Memory.ofReader (fun address =>
          if address = 4 then some 0x2A else if address = 8 then some 0x2B else none)⟩
    placed.backed 8 ∧ placed.permissionAt 8 = none ∧ placed.restrictedRead 8 = none := by
  simp [backed, restrictedRead, restrictedMemory, permissionAt, scope,
    Memory.mem_footprint, Machine.Memory.restrictScope,
    Machine.Memory.ofReader, Span.Absolute.stop]

example :
    let placed : Placed :=
      ⟨⟨4, 3⟩, by decide, ⟨true, false, false⟩,
        Machine.Memory.ofReader (fun address => if address = 7 then some 0x2A else none)⟩
    placed.span.start + placed.span.length = 7 ∧
      placed.permissionAt 7 = none ∧ placed.restrictedRead 7 = none := by
  simp [restrictedRead, restrictedMemory, permissionAt, scope,
    Machine.Memory.restrictScope, Machine.Memory.ofReader, Span.Absolute.stop]

end Placed

end Silmaril.Process.Permission
