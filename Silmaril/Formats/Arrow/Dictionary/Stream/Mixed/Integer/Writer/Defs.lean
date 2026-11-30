module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Integer.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Writer.Defs

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Integer.Writer

open Signed.Writer (RecordColumn)

inductive FieldInput where
  | plain (field : Arrow.Field)
  | dictionary (field : Field) (indexType : DictionaryIndexType) (base : DictionaryValues)

def FieldInput.field : FieldInput → IntegerMixedField
  | .plain field => .plain field
  | .dictionary field index _ => .dictionary field index

def FieldInput.widthInput : FieldInput → Signed.Writer.FieldInput
  | .plain field => .plain field
  | .dictionary field index base => .dictionary field index.width base

/-- Supply fields and records in schema order and one full base per
dictionary field. Base frames follow the checked permutation of IDs. -/
structure Input where
  columns : List FieldInput
  baseOrder : List Int
  records : List (List RecordColumn)

def Input.fields (input : Input) : List IntegerMixedField :=
  input.columns.map FieldInput.field

def Input.bases (input : Input) : Many.Bases :=
  (input.columns.filterMap (Signed.Writer.FieldInput.base? ∘ FieldInput.widthInput)).map
    fun (field, values) => (field.id, values)

inductive Error where
  | shape (cause : Signed.Writer.Error)
  | indexWidth (ordinal column : Nat) (id : Int) (row : Nat) (indexType : DictionaryIndexType) (index : Int)
  | readback (cause : Many.OpenError)
  | readbackMismatch
  deriving DecidableEq, Repr

def Representable (indexType : DictionaryIndexType) (index : Int) : Prop :=
  if indexType.signed then Signed.Writer.Representable indexType.width index
  else 0 ≤ index ∧ index < Int.ofNat (2 * Signed.signBit indexType.width)

instance (indexType : DictionaryIndexType) (index : Int) : Decidable (Representable indexType index) := by
  unfold Representable
  infer_instance

def reference (input : Input) : Option (List Batch) :=
  input.records.mapM (Signed.Writer.referenceBatch (input.columns.map FieldInput.widthInput))

namespace Internal

open File.Writer.Internal (fieldFragmentFor)
open Many.Internal (recordFrameWork)
open Many.Writer.Internal (orderBases schemaPayloadWith)
open Signed.Writer.Internal (RecordPlan assembleWith checkRepresentableWith expandColumnWith expandRecordsWith
  layoutError prepareBases prepareRecordList schemaFrameWith)

def fragment : IntegerMixedField → Nat × KBytes
  | .plain field => Signed.Writer.Internal.fragment (.plain field)
  | .dictionary field index => (16, fieldFragmentFor field (8 * index.width.bytes) index.signed)

def schemaFrame (fields : List IntegerMixedField) : KBytes :=
  schemaFrameWith (schemaPayloadWith (fields.map fragment))

def prepareRecords (limits : Limits) (input : Input) : Except Error (List RecordPlan) := do
  if !(input.columns.drop limits.stream.ipc.fields).isEmpty then
    throw (.shape (.shape (.encoding (.wire (.limit .fields)))))
  let columns := input.columns.map FieldInput.widthInput
  let (initial, _) ← (prepareBases limits columns (fun width _ => recordFrameWork width)).mapError .shape
  -- Signedness leaves both buffer arity and the width-based row charge unchanged.
  let (plans, _) ← (prepareRecordList limits (input.fields.map widthField) input.records input.bases.length
    initial).mapError .shape
  return plans

abbrev Binding := Signed.Writer.Internal.Binding × Bool

def FieldInput.binding (field : FieldInput) : Binding :=
  (Signed.Writer.Internal.FieldInput.binding field.widthInput, isSigned field.field)

def expandColumn (ordinal column : Nat) (binding : Binding) (values : RecordColumn) :
    Except Error Signed.ObservedColumn :=
  let check := fun id width indices =>
    let indexType : DictionaryIndexType := ⟨width, binding.2⟩
    checkRepresentableWith (Representable indexType) (fun row => .indexWidth ordinal column id row indexType) indices
  expandColumnWith check (fun id cause => .shape (.index ordinal column id cause))
    (.shape (.columnKind ordinal column)) binding.1 values

def expectedRecords (input : Input) : Except Error (List Batch) :=
  expandRecordsWith expandColumn (.shape layoutError) (input.columns.map FieldInput.binding)
    input.records input.baseOrder.length

def Readback (limits : Limits) (input : Input) (wire : KBytes) : Prop :=
  ∃ bases batches, orderBases input.baseOrder input.bases = some bases ∧
    expectedRecords input = .ok batches ∧
    Integer.read limits wire = .ok ⟨input.fields, bases, batches, .eos (wire.len - 8)⟩

def emitChecked (limits : Limits) (input : Input) : Except Error {wire : KBytes // Readback limits input wire} := do
  let plans ← prepareRecords limits input
  match ordered : orderBases input.baseOrder input.bases with
  | none => throw (.shape (.shape .baseOrder))
  | some bases =>
    match expanded : expectedRecords input with
    | .error cause => throw cause
    | .ok batches =>
      let bytes ← (assembleWith limits input.fields schemaFrame bases plans).mapError .shape
      match checked : Integer.read limits bytes with
      | .error cause => throw (.readback cause)
      | .ok trace =>
        let expected : Trace := ⟨input.fields, bases, batches, .eos (bytes.len - 8)⟩
        if exact : trace = expected then
          return ⟨bytes, bases, batches, ordered, expanded, checked.trans (congrArg Except.ok exact)⟩
        else throw .readbackMismatch

end Internal

/-- Emit a flat uncompressed V5 stream with full bases and ordered records.
Every live index passes wire representability and its own base bounds before
encoding. Return bytes after exact checked readback through EOS. -/
def emit (limits : Limits) (input : Input) : Except Error KBytes :=
  (Internal.emitChecked limits input).map Subtype.val

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Integer.Writer
