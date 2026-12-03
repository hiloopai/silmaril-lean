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

structure Derivation (limits : Limits) where
  bytes : Silmaril.Formats.Bytes
  int32 : Field
  byteArray : Field
  checked : Checked int32 byteArray
  groups : List (List Row)
  opened : openFile limits bytes int32 byteArray = .ok checked
  allLeaves : checked.snapshot.metadata.schema.length = 3
  groupCount : groups.length = checked.snapshot.groupCount
  groupWire : ∀ index, index < checked.snapshot.groupCount →
    ∃ rows, groups[index]? = some rows ∧ GroupWire checked limits index rows

def valid : FormatRelation (Scan.Observation String Value) :=
  fun bytes table => ∃ (limits : Limits) (derivation : Derivation limits),
    derivation.bytes = bytes ∧ observation derivation.int32 derivation.byteArray derivation.groups = table

inductive Feature where
  | plain
  | uncompressed
  | int32
  | byteArray
  deriving DecidableEq, Repr

def used : Silmaril.Formats.Bytes → Scan.Observation String Value → Set Feature :=
  fun _ _ => {Feature.plain, Feature.uncompressed, Feature.int32, Feature.byteArray}

def profile (allowed : Set Feature) : FormatRelation (Scan.Observation String Value) :=
  FormatRelation.restricted valid used allowed

def exactProfile : Set Feature :=
  {Feature.plain, Feature.uncompressed, Feature.int32, Feature.byteArray}

end Silmaril.Formats.Parquet.WholeFile
