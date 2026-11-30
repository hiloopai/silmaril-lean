module

public import Silmaril.Formats.Arrow.Events.Defs
public import Silmaril.Formats.Arrow.Metadata.Defs
public import Init.Data.SInt.Basic

/-! Typed row filtering for flat Int32 and Utf8 Arrow events. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.RowFilter

open Silmaril.Relational

def Scalar : FieldType → Type
  | .int32 => Int32
  | .utf8 => String

variable {Id Error : Type*} {source : Scan.Schema Id FieldType}

/-- A position together with its declared type. Field names need not be unique. -/
abbrev Column (source : Scan.Schema Id FieldType) (kind : FieldType) :=
  {i : Fin source.width // (source.kind i).2 = kind}

def Column.get {kind : FieldType} (column : Column source kind) (row : Scan.Row source Scalar) :
    Option (Scalar kind) :=
  cast (congrArg (Option ∘ Scalar) column.property) (row column.val)

/-- The bounded predicate language compares signed Int32 and exact Utf8 strings.
Null tests are available for either kind. -/
inductive Predicate (source : Scan.Schema Id FieldType) where
  | constant (result : Option Bool)
  | int32Lt (column : Column source .int32) (bound : Int32)
  | utf8Eq (column : Column source .utf8) (text : String)
  | isNull (position : Fin source.width)

/-- Comparisons on null give unknown. A null test always gives true or false. -/
def Predicate.eval : Predicate source → Scan.Predicate source Scalar
  | .constant result, _ => result
  | .int32Lt column bound, row => (column.get row).map fun n => decide (n < bound)
  | .utf8Eq column text, row => (column.get row).map fun s => s == text
  | .isNull position, row => some (row position).isNone

/-- Form an event batch from the true rows in an ordered, typed table. -/
def batchOfSelectedRows (predicate : Predicate source) (rows : Scan.Table source Scalar) :
    Events.Batch source Scalar :=
  AlignedColumns.ofRows (Scan.select predicate.eval rows)

/-- Keep only true rows, retaining their position order and multiplicity. -/
def filterBatch (predicate : Predicate source) (batch : Events.Batch source Scalar) :
    Events.Batch source Scalar :=
  batchOfSelectedRows predicate batch.toRows

/-- Apply one filter at each batch ordinal, retaining even batches with no
survivors, and carry the terminal outcome through unchanged. -/
def filterTrace (predicate : Predicate source) (trace : Events.Trace source Scalar Error) :
    Events.Trace source Scalar Error :=
  ⟨trace.batches.map (filterBatch predicate), trace.termination⟩

/-- Bind a predicate at the opened schema. An open error passes through unchanged. -/
def filterEvents (stream : Events.EventStream Id Scalar Error)
    (predicate : (schema : Scan.Schema Id FieldType) → Predicate schema) :
    Events.EventStream Id Scalar Error :=
  stream.map fun ⟨schema, trace⟩ => ⟨schema, filterTrace (predicate schema) trace⟩

end Silmaril.Formats.Arrow.RowFilter
