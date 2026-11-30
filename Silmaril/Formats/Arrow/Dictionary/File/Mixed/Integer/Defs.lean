module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Signed.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Integer.Defs

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Integer

abbrev Limits := Many.Limits
abbrev OpenError := Many.OpenError
abbrev BatchError := Signed.BatchError
abbrev Observation := Signed.Observation

/-- The schema and both vectors come from the original footer. The
checked physical layout is independent of record and dictionary ordinals. -/
structure Index (limits : Limits) (input : KBytes) where
  wireBound : input.len ≤ limits.file.wireBytes
  span : FileReader.FooterSpan input
  footer : IntegerMixedFileFooter
  footerRead : readIntegerMixedFileFooter limits.file.ipc (input.slice span.start span.length) = .ok footer
  layout : Many.Internal.LayoutFor readIntegerMixedFields limits input span footer.fields
    footer.dictionaries footer.records
  frames : Many.Internal.Frames limits input footer.fields.length footer.dictionaries footer.records
  bindings : {bindings : List (Stream.Mixed.Integer.Internal.Binding frames.bases) //
    bindings.map Stream.Mixed.Integer.Internal.Binding.field = footer.fields}

def Index.bases {limits : Limits} {input : KBytes} (index : Index limits input) : Stream.Many.Bases :=
  index.frames.bases

def Index.records {limits : Limits} {input : KBytes} (index : Index limits input) :
    List (RecordBlock (Many.narrow limits index.footer.fields.length) input) :=
  index.frames.recordBlocks

/-- Open an uncompressed mixed V5 file with signed or unsigned dictionary
indices. Every declared ID needs exactly one full Utf8 base. -/
def readIndex (limits : Limits) (input : KBytes) : Except OpenError (Index limits input) := do
  let ⟨span, wireBound⟩ ← (File.Internal.openFooter limits.file input).mapError .file
  match footerRead : readIntegerMixedFileFooter limits.file.ipc (input.slice span.start span.length) with
  | .error cause => throw (.file (.footer cause))
  | .ok footer =>
    let dictionaries := Stream.Mixed.Integer.dictionaryFields footer.fields
    let layout ← Many.Internal.checkLayoutFor readIntegerMixedFields limits input span footer.fields
      dictionaries footer.dictionaries footer.records
    let frames ← Many.Internal.checkFramesWith limits input footer.fields.length
      (Stream.Mixed.Integer.rowWork footer.fields) dictionaries layout.work footer.dictionaries footer.records
    let bindings ← (Stream.Mixed.Integer.Internal.bindFields frames.bases footer.fields).mapError fun
      | .missingBase id => .missingBase id
      | _ => .file (.schema (.malformed .batchLayout))
    return ⟨wireBound, span, footer, footerRead, layout, frames, bindings⟩

def Index.readRecord {limits : Limits} {input : KBytes} (index : Index limits input)
    (record : RecordBlock (Many.narrow limits index.footer.fields.length) input) :
    Except BatchError Stream.Mixed.Integer.Batch :=
  let descriptor := record.descriptor
  (Stream.Mixed.Integer.Internal.decodeRecord (Many.narrow limits index.footer.fields.length) input
    (descriptor.offset + descriptor.metadataLength) index.bindings.val record.block.message).mapError
    (Signed.BatchError.mk descriptor.offset)

/-- Read one body by its zero-based record-footer ordinal. -/
def Index.readBatchAt {limits : Limits} {input : KBytes} (index : Index limits input) (n : Nat) :
    Except BatchError (Option Stream.Mixed.Integer.Batch) :=
  index.records[n]?.mapM index.readRecord

/-- Observe footer order through the first failing body. Its absolute
offset is reported alongside the localized decode error. -/
def Index.observe {limits : Limits} {input : KBytes} (index : Index limits input) : Observation :=
  let (batches, failure) := File.Internal.observePrefix index.readRecord index.records
  ⟨batches, failure⟩

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Integer
