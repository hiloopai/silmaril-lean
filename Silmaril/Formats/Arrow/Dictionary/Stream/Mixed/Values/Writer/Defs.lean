module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Integer.Writer.Defs

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Writer

open Signed.Writer (RecordColumn)
open Arrow.Writer (ColumnValues)

inductive FieldInput where
  | plain (field : Arrow.Field)
  | dictionary (field : Field) (valueType : Arrow.FieldType) (indexType : DictionaryIndexType)
      (base : ColumnValues)

def FieldInput.field : FieldInput → MixedValueField
  | .plain field => .plain field
  | .dictionary field kind index _ => .dictionary field kind index

def FieldInput.base? : FieldInput → Option (Int × ColumnValues)
  | .plain _ => none
  | .dictionary field _ _ base => some (field.id, base)

/-- Fields and record columns are in schema order. Each dictionary declares
its value and index types and supplies its full base. The base frame order
is a permutation of the declared IDs. -/
structure Input where
  columns : List FieldInput
  baseOrder : List Int
  records : List (List RecordColumn)

def Input.fields (input : Input) : List MixedValueField := input.columns.map FieldInput.field

def Input.bases (input : Input) : List (Int × ColumnValues) := input.columns.filterMap FieldInput.base?

def observeBase (base : Int × ColumnValues) : Int × TypedColumn :=
  (base.1, ⟨base.2.type, base.2.observe⟩)

inductive Error where
  | shape (cause : Signed.Writer.Error)
  | baseType (id : Int) (declared supplied : Arrow.FieldType)
  | indexWidth (ordinal column : Nat) (id : Int) (row : Nat) (indexType : DictionaryIndexType) (index : Int)
  | readback (cause : Many.OpenError)
  | readbackMismatch
  deriving DecidableEq, Repr

def ObservedColumn.indices? : Values.ObservedColumn → Option Signed.Indices
  | .plain _ => none
  | .dictionary indices _ => some indices

def referenceColumn : FieldInput → RecordColumn → Option Values.ObservedColumn
  | .plain ⟨_, _, .int32⟩, .int32 values => some (.plain (ColumnValues.int32 values).observe)
  | .plain ⟨_, _, .utf8⟩, .utf8 values => some (.plain (ColumnValues.utf8 values).observe)
  | .dictionary _ kind _ base, .indices indices =>
    (Signed.referenceExpand base.observe indices).map fun values => .dictionary indices ⟨kind, values⟩
  | _, _ => none

def referenceBatch := Signed.Writer.referenceBatchWith referenceColumn

def reference (input : Input) : Option (List Batch) :=
  input.records.mapM (referenceBatch input.columns)

namespace Internal

open File.Writer.Internal (dictionarySizeFor fieldSizeFor typedDictionaryFrame typedFieldFragment)
open Many.Internal (forWidth recordFrameWork)
open Many.Writer.Internal (Budget checkBaseValues checkSchemaWith orderBases schemaPayloadSizeWith schemaPayloadWith)
open Signed.Writer.Internal (RecordPlan assembleFrames checkRepresentableWith expandRecordsWith layoutError
  prepareRecordList schemaFrameWith)

def fragment : MixedValueField → Nat × KBytes
  | .plain field => Signed.Writer.Internal.fragment (.plain field)
  | .dictionary field kind index => (16, typedFieldFragment field kind (8 * index.width.bytes) index.signed)

def fieldSize : MixedValueField → Nat
  | .plain field => Signed.Writer.Internal.fieldSize (.plain field)
  | .dictionary field kind _ => fieldSizeFor field kind

def schemaFrame (fields : List MixedValueField) : KBytes :=
  schemaFrameWith (schemaPayloadWith (fields.map fragment))

def prepareBases (limits : Limits) (input : Input) : Except Error (Budget × Nat) := do
  if !(input.columns.drop limits.stream.ipc.fields).isEmpty then
    throw (.shape (.shape (.encoding (.wire (.limit .fields)))))
  let fields := input.fields
  let dictionaries := dictionaryFields fields
  if dictionaries.isEmpty then throw (.shape .schemaKinds)
  let bases := input.bases
  let baseMetadata := bases.foldl (fun size (_, base) => max size (dictionarySizeFor base.type)) 0
  let initial ← (checkSchemaWith limits fields.length dictionaries
    (48 + schemaPayloadSizeWith (fields.map fieldSize)) baseMetadata).mapError (.shape ∘ .shape)
  for column in input.columns do
    if let .dictionary field kind _ base := column then
      if kind != base.type then throw (.baseType field.id kind base.type)
  (checkBaseValues limits fields.length (bases.map Prod.snd) initial
    (recordFrameWork fields.length)).mapError (.shape ∘ .shape)

inductive Binding where
  | plain (kind : Arrow.FieldType)
  | dictionary (id : Int) (kind : Arrow.FieldType) (index : DictionaryIndexType)
      (cells : Array (Option Value))

def FieldInput.binding : FieldInput → Binding
  | .plain field => .plain field.type
  | .dictionary field kind index base => .dictionary field.id kind index base.observe.toArray

def expandColumn (ordinal column : Nat) :
    Binding → RecordColumn → Except Error Values.ObservedColumn
  | .plain .int32, .int32 values => .ok (.plain (ColumnValues.int32 values).observe)
  | .plain .utf8, .utf8 values => .ok (.plain (ColumnValues.utf8 values).observe)
  | .dictionary id kind indexType base, .indices indices => do
    checkRepresentableWith (Integer.Writer.Representable indexType)
      (fun row => .indexWidth ordinal column id row indexType) indices
    let values ← (Signed.expandFrom base 0 indices).mapError (.shape ∘ .index ordinal column id)
    return .dictionary indices ⟨kind, values⟩
  | _, _ => .error (.shape (.columnKind ordinal column))

def expectedRecords (input : Input) : Except Error (List Batch) :=
  expandRecordsWith expandColumn (.shape layoutError) (input.columns.map FieldInput.binding)
    input.records input.baseOrder.length

def Readback (limits : Limits) (input : Input) (wire : KBytes) : Prop :=
  ∃ bases batches, orderBases input.baseOrder input.bases = some bases ∧
    expectedRecords input = .ok batches ∧
    Values.read limits wire = .ok ⟨input.fields, bases.map observeBase, batches, .eos (wire.len - 8)⟩

def emitChecked (limits : Limits) (input : Input) : Except Error {wire : KBytes // Readback limits input wire} := do
  let (budget, _) ← prepareBases limits input
  let fields := input.fields
  let (plans, _) ← (prepareRecordList limits (fields.map physical) input.records
    input.bases.length budget).mapError .shape
  match ordered : orderBases input.baseOrder input.bases with
  | none => throw (.shape (.shape .baseOrder))
  | some bases =>
    match expanded : expectedRecords input with
    | .error cause => throw cause
    | .ok batches =>
      let baseFrames := bases.mapM fun (id, base) =>
        (typedDictionaryFrame (forWidth limits fields.length) id false base).mapError Many.Writer.Error.encoding
      let bytes ← (assembleFrames limits fields schemaFrame baseFrames plans).mapError .shape
      match checked : Values.read limits bytes with
      | .error cause => throw (.readback cause)
      | .ok trace =>
        let expected : Trace := ⟨fields, bases.map observeBase, batches, .eos (bytes.len - 8)⟩
        if exact : trace = expected then
          return ⟨bytes, bases, batches, ordered, expanded, checked.trans (congrArg Except.ok exact)⟩
        else throw .readbackMismatch

end Internal

/-- Emit validated typed bases and records through exact modern EOS. A base
cell may be null even when the field requires every record index to be live. -/
def emit (limits : Limits) (input : Input) : Except Error KBytes :=
  (Internal.emitChecked limits input).map Subtype.val

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Writer
