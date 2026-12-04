module

public import Silmaril.Prelude.SegmentMap.TaggedScope.Thms
public import Silmaril.Process.Permission.Placed

/-!
# Permission-tagged finite ranges

`Ranges` adapts a disjoint tagged scope to process permissions.  The tag
projection is explicit, while the byte observation is the source memory
restricted to the union of all declared scopes.
-/

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Process.Permission

open Silmaril
open Silmaril.Machine
open Silmaril.PossibleString
open Silmaril.PossibleString.Footprint
open Silmaril.SegmentMap

universe u

structure Ranges (Tag : Type u) where
  table : TaggedScope Tag
  permissions : Tag → Process.Permissions
  memory : Machine.Memory

namespace Ranges

variable {Tag : Type u}

def scope (ranges : Ranges Tag) : Footprint :=
  ranges.table.scope

instance (ranges : Ranges Tag) : DecidablePred (fun address => address ∈ ranges.scope) := by
  intro address
  change Decidable (address ∈ ranges.table.scope)
  cases h : ranges.table.lookup address with
  | none =>
      exact isFalse (by
        intro inside
        rw [TaggedScope.scope_mem_iff_exists_cover] at inside
        obtain ⟨leaf, hmem, hcover⟩ := inside
        have hsome := (TaggedScope.lookup_eq_some_iff).mpr ⟨hmem, hcover⟩
        rw [h] at hsome
        cases hsome)
  | some leaf =>
      exact isTrue (by
        rw [TaggedScope.scope_mem_iff_exists_cover]
        exact ⟨leaf, (TaggedScope.lookup_eq_some_iff.mp h).1,
          (TaggedScope.lookup_eq_some_iff.mp h).2⟩)

def restrictedMemory (ranges : Ranges Tag) : Machine.Memory :=
  Machine.Memory.restrictScope ranges.scope ranges.memory

/-- Observe the permission attached to the unique covering declaration. -/
def permissionAt (ranges : Ranges Tag) (address : Nat) : Option Process.Permissions :=
  ranges.table.lookup address |>.map (fun leaf => ranges.permissions leaf.tag)

def restrictedRead (ranges : Ranges Tag) (address : Nat) : Option UInt8 :=
  ranges.restrictedMemory.readByte? address

def backed (ranges : Ranges Tag) (address : Nat) : Prop :=
  address ∈ ranges.memory.footprint

theorem restricted_footprint (ranges : Ranges Tag) :
    ranges.restrictedMemory.footprint = ranges.scope.cells ∩ ranges.memory.footprint := by
  change (ofSupport (Machine.Memory.restrictScope ranges.scope ranges.memory).point).cells = _
  rw [Machine.Memory.point_restrictScope, ofSupport_restrict]
  rfl

theorem permissionAt_of_mem {ranges : Ranges Tag} {address : Nat} {leaf : Leaf Tag}
    (lookup : ranges.table.lookup address = some leaf) :
    ranges.permissionAt address = some (ranges.permissions leaf.tag) := by
  simp [permissionAt, lookup]

theorem permissionAt_of_not_mem {ranges : Ranges Tag} {address : Nat}
    (lookup : ranges.table.lookup address = none) :
    ranges.permissionAt address = none := by
  simp [permissionAt, lookup]

/-! ## Canonical single-range adapter -/

def singleton (tag : Tag) (span : Span.Absolute) (positive : 0 < span.length)
    (permissions : Tag → Process.Permissions) (memory : Machine.Memory) : Ranges Tag :=
  { table :=
      { leaves := [{ tag := tag, span := span, positive := positive }]
        disjoint := by simp }
    permissions := permissions
    memory := memory }

def ofPlaced (placed : Placed) : Ranges Process.Permissions :=
  singleton placed.permissions placed.span placed.nonempty id placed.memory

theorem ofPlaced_scope (placed : Placed) :
    (ofPlaced placed).scope = placed.scope := by
  unfold scope ofPlaced singleton Placed.scope TaggedScope.scope union Leaf.scope
    Interval.ofAbsolute
  simp [union]

theorem ofPlaced_permissionAt (placed : Placed) (address : Nat) :
    (ofPlaced placed).permissionAt address = placed.permissionAt address := by
  by_cases hcover : placed.span.start ≤ address ∧ address < placed.span.start + placed.span.length
  · simp [ofPlaced, singleton, permissionAt, TaggedScope.lookup, TaggedScope.scan,
      Placed.permissionAt, Placed.scope, hcover, Leaf.covers, Span.Absolute.stop]
  · simp [ofPlaced, singleton, permissionAt, TaggedScope.lookup, TaggedScope.scan,
      Placed.permissionAt, Placed.scope, hcover, Leaf.covers, Span.Absolute.stop]

theorem ofPlaced_restrictedMemory (placed : Placed) :
    (ofPlaced placed).restrictedMemory = placed.restrictedMemory := by
  apply Machine.Memory.ext_readByte?
  intro address
  simp only [restrictedMemory, Placed.restrictedMemory, Memory.restrictScope_readByte?]
  have hs : address ∈ (ofPlaced placed).scope ↔ address ∈ placed.scope := by
    rw [ofPlaced_scope]
  by_cases h : address ∈ (ofPlaced placed).scope
  · have h' : address ∈ placed.scope := hs.mp h
    have hscope : address ∈ (ofPlaced placed).scope := by
      exact h
    simp only [hscope, h']
    rfl
  · have h' : address ∉ placed.scope := fun inside => h (hs.mpr inside)
    have hscope : address ∉ (ofPlaced placed).scope := by
      intro inside
      exact h inside
    simp only [hscope, h']
    rfl

theorem ofPlaced_restrictedRead (placed : Placed) (address : Nat) :
    (ofPlaced placed).restrictedRead address = placed.restrictedRead address := by
  rw [restrictedRead, Placed.restrictedRead, ofPlaced_restrictedMemory]

/-! ## Executable fixtures -/

def fixtureMemory : Machine.Memory :=
  Machine.Memory.ofReader (fun address =>
    if address = 0 then some 0x10 else
    if address = 3 then some 0x13 else
    if address = 4 then some 0x14 else
    if address = 6 then some 0x16 else none)

def leftFixture : Leaf Nat := ⟨1, ⟨0, 2⟩, by decide⟩
def rightFixture : Leaf Nat := ⟨2, ⟨2, 2⟩, by decide⟩
def fixture : Ranges Nat :=
  { table :=
      { leaves := [leftFixture, rightFixture]
        disjoint := by
          simp [leftFixture, rightFixture, Leaf.scope, Interval.ofAbsolute,
            Span.Absolute.stop]
          exact Footprint.disjoint_ofInterval_of_adjacent
            (i := ⟨0, 2⟩) (j := ⟨2, 4⟩) (Or.inl rfl) }
    permissions := fun tag => if tag = 1 then ⟨true, false, false⟩ else ⟨false, false, false⟩
    memory := fixtureMemory }

example : fixture.permissionAt 2 = some (fixture.permissions 2) := by
  simp [fixture, permissionAt, TaggedScope.lookup, TaggedScope.scan, leftFixture,
    rightFixture, Leaf.covers, Span.Absolute.stop]

example : fixture.backed 4 ∧ fixture.permissionAt 4 = none ∧ fixture.restrictedRead 4 = none := by
  have hscope : 4 ∉ fixture.scope := by
    change 4 ∉ fixture.table.scope
    rw [TaggedScope.scope_mem_iff_exists_cover]
    simp [fixture, leftFixture, rightFixture, Leaf.covers, Span.Absolute.stop]
  have hlookup : fixture.table.lookup 4 = none :=
    (TaggedScope.lookup_eq_none_iff).mpr (by
      intro leaf hmem hcover
      exact hscope ((TaggedScope.scope_mem_iff_exists_cover).mpr ⟨leaf, hmem, hcover⟩))
  exact ⟨by simp [backed, fixture, fixtureMemory, Machine.Memory.ofReader,
      Memory.mem_footprint], permissionAt_of_not_mem hlookup,
    by
      change (if 4 ∈ fixture.scope then fixture.memory.readByte? 4 else none) = none
      simp [hscope]⟩

example : fixture.backed 3 ∧ fixture.permissionAt 3 = some (fixture.permissions 2) := by
  simp [backed, fixture, fixtureMemory, permissionAt, TaggedScope.lookup,
    TaggedScope.scan, leftFixture, rightFixture, Leaf.covers, Span.Absolute.stop,
    Memory.mem_footprint, Machine.Memory.ofReader]

example : fixture.permissionAt 1 = some (fixture.permissions 1) ∧ fixture.restrictedRead 1 = none := by
  have hscope : 1 ∈ fixture.scope := by
    change 1 ∈ fixture.table.scope
    rw [TaggedScope.scope_mem_iff_exists_cover]
    exact ⟨leftFixture, by simp [fixture, leftFixture, rightFixture], by
      simp [leftFixture, Leaf.covers, Span.Absolute.stop]⟩
  constructor
  · simp [fixture, permissionAt, TaggedScope.lookup, TaggedScope.scan, leftFixture,
      rightFixture, Leaf.covers, Span.Absolute.stop]
  · change (if 1 ∈ fixture.scope then fixture.memory.readByte? 1 else none) = none
    simp only [hscope, ite_true]
    change fixtureMemory.readByte? 1 = none
    simp [fixtureMemory, Machine.Memory.ofReader]

end Ranges

end Silmaril.Process.Permission
