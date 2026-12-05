module

public import Silmaril.Formats.Parquet.Int32ByteArrayGroup.Defs
public import Silmaril.Semantics.Relational.FormatRelation.Defs

/-! A first declarative whole-file Parquet relation.

The admitted file has exactly two flat leaves, one PLAIN INT32 leaf and one
PLAIN BYTE_ARRAY leaf. All footer row groups and both selected leaves are
accounted for in the derivation. The abstract observation retains ordered
names, nullability, rows, and the physical kind of each position.
-/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile

open Silmaril.Relational
open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.Int32ByteArrayGroup

inductive Kind where
  | int32 (layout : FlatColumn.Layout)
  | byteArray (layout : FlatColumn.Layout)
  deriving DecidableEq, Repr

def Value : Kind → Type
  | .int32 _ => Int32
  | .byteArray _ => Silmaril.Formats.Bytes

def schema (int32 byteArray : Field) : Scan.Schema String Kind :=
  ⟨2, Fin.cases (int32.name, .int32 int32.layout)
    (fun _ => (byteArray.name, .byteArray byteArray.layout))⟩

def valueRow (int32 byteArray : Field) (values : Row) :
    Scan.Row (schema int32 byteArray) Value := by
  refine Fin.cases values.1 ?_
  intro index
  simpa [schema, Value] using values.2

def observation (int32 byteArray : Field) (groups : List (List Row)) :
    Scan.Observation String Value :=
  ⟨schema int32 byteArray, groups.flatten.map (valueRow int32 byteArray)⟩

inductive OrderError where
  | schemaLength (actual : Nat)
  | int32Position (actual : Nat)
  | byteArrayPosition (actual : Nat)
  deriving DecidableEq, Repr

def openFileOrdered (limits : Limits) (source : Silmaril.Formats.Bytes)
    (int32 byteArray : Field) : Except (Error ⊕ OrderError) (Checked int32 byteArray) :=
  match openFile limits source int32 byteArray with
  | .error reason => .error (.inl reason)
  | .ok checked =>
    if checked.int32Binding.columnOrdinal != 0 then
      .error (.inr (.int32Position checked.int32Binding.columnOrdinal))
    else if checked.byteArrayBinding.columnOrdinal != 1 then
      .error (.inr (.byteArrayPosition checked.byteArrayBinding.columnOrdinal))
    else .ok checked

def readFileOrdered (limits : Limits) (source : Silmaril.Formats.Bytes)
    (int32 byteArray : Field) :
    Except (Error ⊕ OrderError) (Scan.Observation String Value) :=
  match openFileOrdered limits source int32 byteArray with
  | .error reason => .error reason
  | .ok checked =>
    if checked.snapshot.metadata.schema.length != 3 then
      .error (.inr (.schemaLength checked.snapshot.metadata.schema.length))
    else
      match (List.range checked.snapshot.groupCount).mapM (checked.readGroup limits) with
      | .error reason => .error (.inl reason)
      | .ok groups => .ok (observation int32 byteArray groups)

structure Derivation (limits : Limits) where
  bytes : Silmaril.Formats.Bytes
  int32 : Field
  byteArray : Field
  checked : Checked int32 byteArray
  groups : List (List Row)
  opened : openFile limits bytes int32 byteArray = .ok checked
  ordered : openFileOrdered limits bytes int32 byteArray = .ok checked
  allLeaves : checked.snapshot.metadata.schema.length = 3
  orderedBindings : checked.int32Binding.columnOrdinal = 0 ∧
    checked.byteArrayBinding.columnOrdinal = 1
  readAll : (List.range checked.snapshot.groupCount).mapM
    (checked.readGroup limits) = .ok groups
  groupCount : groups.length = checked.snapshot.groupCount
  groupWire : ∀ index, index < checked.snapshot.groupCount →
    ∃ rows, groups[index]? = some rows ∧ GroupWire checked limits index rows

/-! `valid` is the fixed two-leaf flat PLAIN profile. It is not the
unrestricted Parquet validity relation. -/
def valid : FormatRelation (Scan.Observation String Value) :=
  fun bytes table => ∃ (limits : Limits) (derivation : Derivation limits),
    derivation.bytes = bytes ∧ observation derivation.int32 derivation.byteArray derivation.groups = table

inductive Feature where
  | plain
  | uncompressed
  | int32
  | byteArray
  deriving DecidableEq, Repr

/-! This is a conservative profile requirement. It does not claim that every
input, including a file with no data pages, actually uses every feature. -/
def requiredFeatures : Silmaril.Formats.Bytes → Scan.Observation String Value → Set Feature :=
  fun _ _ => {Feature.plain, Feature.uncompressed, Feature.int32, Feature.byteArray}

def profile (allowed : Set Feature) : FormatRelation (Scan.Observation String Value) :=
  FormatRelation.restricted valid requiredFeatures allowed

def exactProfile : Set Feature :=
  {Feature.plain, Feature.uncompressed, Feature.int32, Feature.byteArray}

end Silmaril.Formats.Parquet.WholeFile
