module

public import Silmaril.Formats.Feather.V2.Defs
public import Silmaril.Formats.Feather.V2.Mixed.Collection.Checked.Defs

/-! # Feather V2: a widened flat table carrier

The Feather V2 points share one carrier, `AbstractTable`, over Arrow's flat
`Field` and `Row`. Its field types and cells are closed:

* `FieldType` is `int32 | utf8`;
* `Value` is `int32 | utf8`.

Arrow's flat schema reader, layout, body relation and column reader, and
every Feather V2 point and codec, are written against these two types. Adding
another flat type therefore cannot be a local change to one point.

This module adds a wider carrier next to the existing one. It adds signed
`int64` to the field types and cells, and leaves every existing definition
unchanged:

* `Wide.Table` and `Wide.FlatTable`, over `Wide.Field` and `Wide.Row`;
* `widen`, an exact embedding of the existing carrier;
* `narrow?`, its partial inverse, defined exactly on tables without `int64`
  fields or cells;
* `Wide.Rel rel`, which transports any relation over `AbstractTable` along
  the embedding. Its uniqueness follows from the existing `Rel.unique`
  theorems;
* `readFileWith`, the codec-parametric checked reader `Mixed.readFileWith`
  with its table widened. It reads exactly as before: soundness and
  completeness transport from the existing theorems.

No Feather V2 relation produces an `int64` cell yet. The next lift is an
Int64 flat column. Its steps are:

1. a schema reader admitting the signed Int type of bit width 64 into
   `Wide.Field`;
2. an Int64 body column relation and checked reader: a validity bitmap and
   8-byte little-endian values, over the same body and descriptor layout as
   Int32;
3. a record codec over `Wide.Row`, with the existing record codecs embedded
   by `widen`;
4. the whole-file and collection relations over `Wide.Table`, with the
   existing ones transported. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Wide

open Silmaril Silmaril.Formats.Arrow

inductive Type' where
  | int32
  | int64
  | utf8
  deriving DecidableEq, Repr

inductive Value where
  | int32 (value : Int32)
  | int64 (value : Int64)
  | utf8 (value : String)
  deriving DecidableEq, Repr

structure Field where
  name : String
  nullable : Bool
  type : Type'
  deriving DecidableEq, Repr

abbrev Row := List (Option Value)

structure Table where
  fields : List Field
  batches : List (List Row)
  deriving DecidableEq, Repr

structure FlatTable where
  fields : List Field
  rows : List Row
  deriving DecidableEq, Repr

def Table.flatten (table : Table) : FlatTable := ⟨table.fields, table.batches.flatten⟩

/-! ## The embedding of the existing carrier -/

def widenType : FieldType → Type'
  | .int32 => .int32
  | .utf8 => .utf8

def widenValue : Arrow.Value → Value
  | .int32 value => .int32 value
  | .utf8 value => .utf8 value

def widenField (field : Arrow.Field) : Field :=
  ⟨field.name, field.nullable, widenType field.type⟩

def widenRow (row : Arrow.Row) : Row := row.map (Option.map widenValue)

def widen (table : AbstractTable) : Table :=
  ⟨table.fields.map widenField, table.batches.map (·.map widenRow)⟩

def widenFlat (table : V2.FlatTable) : FlatTable :=
  ⟨table.fields.map widenField, table.rows.map widenRow⟩

/-! ## Its partial inverse -/

def narrowType : Type' → Option FieldType
  | .int32 => some .int32
  | .utf8 => some .utf8
  | .int64 => none

def narrowValue : Value → Option Arrow.Value
  | .int32 value => some (.int32 value)
  | .utf8 value => some (.utf8 value)
  | .int64 _ => none

def narrowField (field : Field) : Option Arrow.Field :=
  (narrowType field.type).map fun type => ⟨field.name, field.nullable, type⟩

def narrowCell : Option Value → Option (Option Arrow.Value)
  | none => some none
  | some value => (narrowValue value).map some

def narrowRow (row : Row) : Option Arrow.Row := row.mapM narrowCell

def narrow? (table : Table) : Option AbstractTable := do
  let fields ← table.fields.mapM narrowField
  let batches ← table.batches.mapM (·.mapM narrowRow)
  return ⟨fields, batches⟩

/-- A relation over the existing carrier, transported to the wide one. -/
def Rel (rel : KBytes → AbstractTable → Prop) (input : KBytes) (table : Table) : Prop :=
  ∃ narrow, rel input narrow ∧ widen narrow = table

/-- The codec-parametric whole-file relation, transported. -/
def WholeWireWith (records : List Mixed.RecordCodec) (observation : ObservationLimits)
    (input : KBytes) (table : Table) (slots : List (Option Nat)) : Prop :=
  ∃ narrow, Nonempty (Mixed.WholeWireWith records observation input narrow slots) ∧
    widen narrow = table

/-- The codec-parametric checked reader, with its table widened. -/
def readFileWith (collection : List Mixed.CheckedRecordCodec) (observation : ObservationLimits)
    (input : KBytes) : Except Mixed.CollectionError (Table × List (Option Nat)) :=
  (Mixed.readFileWith collection observation input).map fun (table, slots) =>
    (widen table, slots)

end Silmaril.Formats.Feather.V2.Wide
