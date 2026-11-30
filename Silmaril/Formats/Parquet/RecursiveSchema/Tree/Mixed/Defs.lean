module

public import Silmaril.Formats.Parquet.RecursiveSchema.Boolean.Chunk.Defs
public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Rows.Defs
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Columns.Defs

/-! A shared canonical Tree declaration and original typed leaf reads for
BOOLEAN, signed INT32 and signed INT64. -/

namespace Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed

@[expose] public section

inductive Kind where
  | boolean
  | signed (kind : RecursiveSchema.Kind)
  deriving DecidableEq, Repr

def Kind.physical : Kind → Footer.PhysicalType
  | .boolean => .boolean
  | .signed kind => kind.physical

instance : Repeated.LeafKind Kind where
  physical := Kind.physical
  select
    | .boolean => some ⟨.boolean, rfl⟩
    | .int32 => some ⟨.signed .int32, rfl⟩
    | .int64 => some ⟨.signed .int64, rfl⟩
    | _ => none

abbrev Compiled (limits : Snapshot.Limits) (snapshot : Snapshot.Checked) := Tree.Compiled limits snapshot Kind
abbrev Source (limits : Snapshot.Limits) (bytes : Bytes) := Tree.Source limits bytes Kind

def openFile (limits : Snapshot.Limits) (bytes : Bytes) : Except Repeated.Error (Source limits bytes) :=
  Tree.openFileFor Kind limits bytes

def signedPlan (leaf : LeafPlan Kind) (kind : RecursiveSchema.Kind) : LeafPlan :=
  ⟨leaf.column, ⟨leaf.path.site, kind, leaf.path.ancestors⟩⟩

def booleanPlan (leaf : LeafPlan Kind) : Boolean.Plan :=
  ⟨leaf.path.site, leaf.path.steps⟩

inductive Error where
  | group (cause : Rows.InputError)
  | leaf (column : Nat)
  | signed (column : Nat) (cause : LeafError)
  | boolean (column : Nat) (cause : Boolean.Chunk.Error)
  deriving DecidableEq, Repr

inductive Carrier (snapshot : Snapshot.Checked) (width group column : Nat) (leaf : LeafPlan Kind) where
  | signed {kind : RecursiveSchema.Kind} (typed : leaf.path.kind = .signed kind)
      (original : SignedBinding snapshot width group column) (exact : original.leaf = signedPlan leaf kind)
  | boolean (typed : leaf.path.kind = .boolean)
      (original : Boolean.Chunk.CarrierFor snapshot (booleanPlan leaf) group column)

def booleanLimits (caps : ListPath.Chunk.Limits) : Boolean.Chunk.Limits :=
  ⟨caps.toLimits, caps.maxSlots⟩

variable {limits : Snapshot.Limits} {snapshot : Snapshot.Checked}
variable {width group column : Nat} {leaf : LeafPlan Kind}

def Carrier.Observation : Carrier snapshot width group column leaf → Type
  | .signed .. => ListPath.Chunk.Observation
  | .boolean .. => Boolean.Chunk.Observation

def Carrier.read (caps : ListPath.Chunk.Limits) :
    (carrier : Carrier snapshot width group column leaf) → Except Error carrier.Observation
  | .signed _ original _ => (original.read caps).mapError (.signed column ∘ .chunk)
  | .boolean _ original => (Boolean.Chunk.read (booleanLimits caps) original).mapError (.boolean column)

def Carrier.Wire (caps : ListPath.Chunk.Limits) :
    (carrier : Carrier snapshot width group column leaf) → carrier.Observation → Prop
  | .signed _ original _, observed => ListPath.Chunk.Wire caps original.carrier observed
  | .boolean _ original, observed => Boolean.Chunk.Wire (booleanLimits caps) original observed

structure BoundLeaf (compiled : Compiled limits snapshot) (group column : Nat) where
  leaf : LeafPlan Kind
  selected : compiled.leaves[column]? = some leaf
  carrier : Carrier snapshot compiled.leaves.size group column leaf

structure CheckedLeaf (compiled : Compiled limits snapshot) (caps : ListPath.Chunk.Limits) (group : Nat) where
  column : Nat
  bound : BoundLeaf compiled group column
  observation : bound.carrier.Observation
  original : bound.carrier.read caps = .ok observation

structure GroupLeaves (compiled : Compiled limits snapshot) (caps : Rows.Limits) (group : Nat) where
  admission : Rows.Admitted compiled caps group
  leaves : List (CheckedLeaf compiled caps.chunk group)
  ordered : leaves.map CheckedLeaf.column = List.range compiled.leaves.size

end

public def bindCarrier (snapshot : Snapshot.Checked) (width group column : Nat) (leaf : LeafPlan Kind) :
    Except Error (Carrier snapshot width group column leaf) := do
  match kind : leaf.path.kind with
  | .boolean =>
    let original ← (Boolean.Chunk.bindFor snapshot (booleanPlan leaf) group column).mapError (.boolean column)
    return .boolean kind original
  | .signed signed =>
    let ⟨original, exact⟩ ← (Tree.bindSigned snapshot width group column (signedPlan leaf signed)).mapError (.signed column)
    return .signed kind original exact

public def bindLeaf {limits : Snapshot.Limits} {snapshot : Snapshot.Checked} (compiled : Compiled limits snapshot)
    (group column : Nat) : Except Error (BoundLeaf compiled group column) := do
  match selected : compiled.leaves[column]? with
  | none => throw (.leaf column)
  | some leaf => return ⟨leaf, selected, ← bindCarrier snapshot compiled.leaves.size group column leaf⟩

/-- Check the full group's declared bounds, bind every original column, then
decode the original payloads in physical order. -/
public def readGroupLeaves {limits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    (compiled : Compiled limits snapshot) (caps : Rows.Limits) (group : Nat) : Except Error (GroupLeaves compiled caps group) := do
  let admission ← (Rows.admit compiled caps group).mapError .group
  let ⟨leaves, ordered⟩ ← Columns.checked CheckedLeaf.column (bindLeaf compiled group) (fun column bound =>
    match accepted : bound.carrier.read caps.chunk with
    | .error cause => .error cause
    | .ok observation => .ok ⟨⟨column, bound, observation, accepted⟩, rfl⟩)
    (List.range compiled.leaves.size)
  return ⟨admission, leaves, ordered⟩

end Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed
