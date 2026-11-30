module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Defs
public import Silmaril.Formats.Parquet.RecursiveSchema.ByteArray.Defs
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Columns.Defs

/-! A checked canonical Tree compiler and positional native leaf dispatch
for BOOLEAN, signed INT32/INT64 and opaque unannotated BYTE_ARRAY. -/

namespace Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical

open Repeated (LeafKind)
open Repeated.PlainLeaf (Plan)

@[expose] public section

/-- This kind selects a Parquet decoder and describes physical schema leaves. -/
inductive Kind where
  | mixed (kind : Mixed.Kind)
  | byteArray
  deriving DecidableEq, Repr

def Kind.physical : Kind → Footer.PhysicalType
  | .mixed kind => kind.physical
  | .byteArray => .byteArray

instance : LeafKind Kind where
  physical := Kind.physical
  select
    | .byteArray => some ⟨.byteArray, rfl⟩
    | other => (LeafKind.select (K := Mixed.Kind) other).map fun ⟨kind, exact⟩ => ⟨.mixed kind, exact⟩

abbrev Compiled (limits : Snapshot.Limits) (snapshot : Snapshot.Checked) := Tree.Compiled limits snapshot Kind
abbrev Source (limits : Snapshot.Limits) (bytes : Bytes) := Tree.Source limits bytes Kind

def compile (limits : Snapshot.Limits) (snapshot : Snapshot.Checked) :
    Except Repeated.Error (Compiled limits snapshot) :=
  Tree.compileFor Kind limits snapshot

def openFile (limits : Snapshot.Limits) (bytes : Bytes) : Except Repeated.Error (Source limits bytes) :=
  Tree.openFileFor Kind limits bytes

def mixedPlan (leaf : LeafPlan Kind) (kind : Mixed.Kind) : LeafPlan Mixed.Kind :=
  ⟨leaf.column, ⟨leaf.path.site, kind, leaf.path.ancestors⟩⟩

def binaryPlan (leaf : LeafPlan Kind) : Plan :=
  ⟨leaf.path.site, leaf.path.steps⟩

structure Limits where
  rows : Rows.Limits := {}
  values : Plain.ByteArray.Limits := ({} : ByteArray.Limits).values

def Limits.binary (caps : Limits) : ByteArray.Limits :=
  ⟨Mixed.booleanLimits caps.rows.chunk, caps.values⟩

inductive Error where
  | group (cause : Rows.InputError)
  | leaf (column : Nat)
  | mixed (cause : Mixed.Error)
  | byteArray (column : Nat) (cause : Repeated.PlainLeaf.Chunk.Error)
  deriving DecidableEq, Repr

inductive Carrier (snapshot : Snapshot.Checked) (width group column : Nat) (leaf : LeafPlan Kind) where
  | mixed {kind : Mixed.Kind} (typed : leaf.path.kind = .mixed kind)
      (original : Mixed.Carrier snapshot width group column (mixedPlan leaf kind))
  | byteArray (typed : leaf.path.kind = .byteArray)
      (original : ByteArray.CarrierFor snapshot (binaryPlan leaf) group column)

variable {limits : Snapshot.Limits} {snapshot : Snapshot.Checked}
variable {width group column : Nat} {leaf : LeafPlan Kind}

def Carrier.Observation : Carrier snapshot width group column leaf → Type
  | .mixed _ original => original.Observation
  | .byteArray .. => ByteArray.Observation

def Carrier.read (caps : Limits) :
    (carrier : Carrier snapshot width group column leaf) → Except Error carrier.Observation
  | .mixed _ original => (original.read caps.rows.chunk).mapError .mixed
  | .byteArray _ original => (ByteArray.readFor caps.binary original).mapError (.byteArray column)

def Carrier.Wire (caps : Limits) :
    (carrier : Carrier snapshot width group column leaf) → carrier.Observation → Prop
  | .mixed _ original, observed => original.Wire caps.rows.chunk observed
  | .byteArray _ original, observed => ByteArray.WireFor caps.binary original observed

structure BoundLeaf (compiled : Compiled limits snapshot) (group column : Nat) where
  leaf : LeafPlan Kind
  selected : compiled.leaves[column]? = some leaf
  carrier : Carrier snapshot compiled.leaves.size group column leaf

structure CheckedLeaf (compiled : Compiled limits snapshot) (caps : Limits) (group : Nat) where
  column : Nat
  bound : BoundLeaf compiled group column
  observation : bound.carrier.Observation
  original : bound.carrier.read caps = .ok observation

structure GroupLeaves (compiled : Compiled limits snapshot) (caps : Limits) (group : Nat) where
  admission : Rows.Admitted compiled caps.rows group
  leaves : List (CheckedLeaf compiled caps group)
  ordered : leaves.map CheckedLeaf.column = List.range compiled.leaves.size

end

public def bindLeaf {limits : Snapshot.Limits} {snapshot : Snapshot.Checked} (compiled : Compiled limits snapshot)
    (group column : Nat) : Except Error (BoundLeaf compiled group column) := do
  match selected : compiled.leaves[column]? with
  | none => throw (.leaf column)
  | some leaf =>
    match kind : leaf.path.kind with
    | .mixed mixed =>
      let original ← (Mixed.bindCarrier snapshot compiled.leaves.size group column (mixedPlan leaf mixed)).mapError .mixed
      return ⟨leaf, selected, .mixed kind original⟩
    | .byteArray =>
      let original ← (ByteArray.bindFor snapshot (binaryPlan leaf) group column).mapError (.byteArray column)
      return ⟨leaf, selected, .byteArray kind original⟩

/-- Admit the group's budgets, bind all original columns, then read in
physical order. Source refusals retain the reached decoder's original cause. -/
public def readGroupLeaves {limits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    (compiled : Compiled limits snapshot) (caps : Limits) (group : Nat) : Except Error (GroupLeaves compiled caps group) := do
  let admission ← (Rows.admit compiled caps.rows group).mapError .group
  let ⟨leaves, ordered⟩ ← Columns.checked CheckedLeaf.column (bindLeaf compiled group) (fun column bound =>
    match accepted : bound.carrier.read caps with
    | .error cause => .error cause
    | .ok observation => .ok ⟨⟨column, bound, observation, accepted⟩, rfl⟩)
    (List.range compiled.leaves.size)
  return ⟨admission, leaves, ordered⟩

end Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical
