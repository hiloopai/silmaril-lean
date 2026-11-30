module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Signed.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Defs

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values

open Stream.Mixed.Values (Bases Batch TypedColumn)
open Many (BaseBlock)

abbrev Limits := Many.Limits
abbrev OpenError := Many.OpenError
abbrev BatchError := Signed.BatchError

structure Observation where
  batches : List Batch
  failure : Option BatchError
  deriving DecidableEq, Repr

namespace Internal

def declarations (fields : List MixedValueField) : List (Int × Arrow.FieldType) :=
  (Stream.Mixed.Values.baseDeclarations fields).map fun (field, kind) => (field.id, kind)

inductive BasesDecoded (kinds : List (Int × Arrow.FieldType)) {limits : File.Limits} {input : KBytes} :
    List (BaseBlock limits input) → Bases → Prop
  | nil : BasesDecoded kinds [] []
  | cons {base rest kind values tail}
      (declared : kinds.lookup base.id = some kind)
      (decoded : Stream.Mixed.Values.Internal.readBase limits input
        (base.descriptor.offset + base.descriptor.metadataLength) base.block.message kind = .ok values)
      (suffix : BasesDecoded kinds rest tail) :
      BasesDecoded kinds (base :: rest) ((base.id, values) :: tail)

/-- Decode checked bases in dictionary-footer order using each ID's value type. -/
def loadBases {limits : File.Limits} {input : KBytes} (kinds : List (Int × Arrow.FieldType)) (ordinal : Nat) :
    (blocks : List (BaseBlock limits input)) → Except OpenError {bases : Bases // BasesDecoded kinds blocks bases}
  | [] => .ok ⟨[], .nil⟩
  | base :: rest => do
    let refuse := Many.OpenError.block (.dictionary ordinal) base.descriptor.offset
    match declared : kinds.lookup base.id with
    | none => throw (refuse (.unknownId base.id))
    | some kind =>
      match decoded : Stream.Mixed.Values.Internal.readBase limits input
          (base.descriptor.offset + base.descriptor.metadataLength) base.block.message kind with
      | .error cause => throw (refuse (.message cause))
      | .ok values =>
        let suffix ← loadBases kinds (ordinal + 1) rest
        return ⟨(base.id, values) :: suffix.val, .cons declared decoded suffix.property⟩

end Internal

structure Index (limits : Limits) (input : KBytes) where
  wireBound : input.len ≤ limits.file.wireBytes
  span : FileReader.FooterSpan input
  footer : MixedValueFileFooter
  footerRead : readMixedValueFileFooter limits.file.ipc (input.slice span.start span.length) = .ok footer
  layout : Many.Internal.LayoutFor readMixedValueFields limits input span footer.fields
    footer.dictionaries footer.records
  frames : Many.Internal.FrameHeaders limits input footer.fields.length footer.dictionaries footer.records
  bases : Bases
  decoded : Internal.BasesDecoded (Internal.declarations footer.fields) frames.baseBlocks bases
  bindings : {bindings : List (Stream.Mixed.Values.Internal.Binding bases) //
    bindings.map Stream.Mixed.Values.Internal.Binding.field = footer.fields}

def Index.records {limits : Limits} {input : KBytes} (index : Index limits input) :
    List (RecordBlock (Many.narrow limits index.footer.fields.length) input) :=
  index.frames.recordBlocks

/-- Open a bounded, flat uncompressed V5 file with Utf8 and Int32 dictionary
values. Each ID has one full base. The original record bodies are read on demand. -/
def readIndex (limits : Limits) (input : KBytes) : Except OpenError (Index limits input) := do
  let ⟨span, wireBound⟩ ← (File.Internal.openFooter limits.file input).mapError .file
  match footerRead : readMixedValueFileFooter limits.file.ipc (input.slice span.start span.length) with
  | .error cause => throw (.file (.footer cause))
  | .ok footer =>
    let dictionaries := Stream.Mixed.Values.dictionaryFields footer.fields
    let layout ← Many.Internal.checkLayoutFor readMixedValueFields limits input span footer.fields
      dictionaries footer.dictionaries footer.records
    let frames ← Many.Internal.checkFrameHeaders limits input footer.fields.length
      (Stream.Mixed.Values.rowWork footer.fields) dictionaries layout.work footer.dictionaries footer.records
    let bases ← Internal.loadBases (Internal.declarations footer.fields) 0 frames.baseBlocks
    let bindings ← (Stream.Mixed.Values.Internal.bindFields bases.val footer.fields).mapError fun
      | .stream (.missingBase id) => .missingBase id
      | _ => .file (.schema (.malformed .batchLayout))
    return ⟨wireBound, span, footer, footerRead, layout, frames, bases.val, bases.property, bindings⟩

def Index.readRecord {limits : Limits} {input : KBytes} (index : Index limits input)
    (record : RecordBlock (Many.narrow limits index.footer.fields.length) input) : Except BatchError Batch :=
  let descriptor := record.descriptor
  (Stream.Mixed.Values.Internal.decodeRecord (Many.narrow limits index.footer.fields.length) input
    (descriptor.offset + descriptor.metadataLength) index.bindings.val record.block.message).mapError
    (Signed.BatchError.mk descriptor.offset)

/-- Select a record by footer ordinal, independently of any earlier body error. -/
def Index.readBatchAt {limits : Limits} {input : KBytes} (index : Index limits input) (ordinal : Nat) :
    Except BatchError (Option Batch) :=
  index.records[ordinal]?.mapM index.readRecord

/-- Observe footer order through the first failed body and retain the completed prefix. -/
def Index.observe {limits : Limits} {input : KBytes} (index : Index limits input) : Observation :=
  let (batches, failure) := File.Internal.observePrefix index.readRecord index.records
  ⟨batches, failure⟩

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values
