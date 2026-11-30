module

public import Silmaril.Formats.Arrow.Dictionary.File.Many.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Utf8.Defs

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed

open Stream.Mixed.Utf8 (Batch)

abbrev Limits := Many.Limits
abbrev OpenError := Many.OpenError

structure BatchError where
  offset : Nat
  cause : Stream.Mixed.Utf8.Error
  deriving DecidableEq, Repr

structure Observation where
  batches : List Batch
  failure : Option BatchError
  deriving DecidableEq, Repr

/-- The two footer vectors retain ordinal order. The physical layout is
checked separately for exact extents before any base body is decoded. -/
structure Index (limits : Limits) (input : KBytes) where
  wireBound : input.len ≤ limits.file.wireBytes
  span : FileReader.FooterSpan input
  footer : MixedFileFooter
  footerRead : readMixedFileFooter limits.file.ipc (input.slice span.start span.length) = .ok footer
  layout : Many.Internal.LayoutFor readMixedFlatFields limits input span footer.fields
    footer.dictionaries footer.records
  frames : Many.Internal.Frames limits input footer.fields.length footer.dictionaries footer.records
  bindings : {bindings : List (Stream.Mixed.Utf8.Internal.Binding frames.bases) //
    bindings.map Stream.Mixed.Utf8.Internal.Binding.field = footer.fields}

def Index.bases {limits : Limits} {input : KBytes} (index : Index limits input) : Stream.Many.Bases :=
  index.frames.bases

def Index.records {limits : Limits} {input : KBytes} (index : Index limits input) :
    List (RecordBlock (Many.narrow limits index.footer.fields.length) input) :=
  index.frames.recordBlocks

/-- Open a flat, uncompressed V5 file with primitive value fields and
distinct dictionary fields. Each declared ID needs exactly one full base. -/
def readIndex (limits : Limits) (input : KBytes) : Except OpenError (Index limits input) := do
  let ⟨span, wireBound⟩ ← (File.Internal.openFooter limits.file input).mapError .file
  match footerRead : readMixedFileFooter limits.file.ipc (input.slice span.start span.length) with
  | .error cause => throw (.file (.footer cause))
  | .ok footer =>
    let dictionaries := Stream.Mixed.Utf8.dictionaryFields footer.fields
    let layout ← Many.Internal.checkLayoutFor readMixedFlatFields limits input span footer.fields
      dictionaries footer.dictionaries footer.records
    let frames ← Many.Internal.checkFrames limits input footer.fields.length dictionaries layout.work
      footer.dictionaries footer.records
    let bindings ← (Stream.Mixed.Utf8.Internal.bindFields frames.bases footer.fields).mapError fun
      | .missingBase id => .missingBase id
      | _ => .file (.schema (.malformed .batchLayout))
    return ⟨wireBound, span, footer, footerRead, layout, frames, bindings⟩

def bodyLimits (limits : Limits) (width : Nat) : Stream.Limits :=
  let file := Many.narrow limits width
  ⟨file.ipc, file.wireBytes, file.entries, file.totalRows⟩

def Index.readRecord {limits : Limits} {input : KBytes} (index : Index limits input)
    (record : RecordBlock (Many.narrow limits index.footer.fields.length) input) :
    Except BatchError Batch :=
  let descriptor := record.descriptor
  (Stream.Mixed.Utf8.Internal.decodeRecord (bodyLimits limits index.footer.fields.length) input
    (descriptor.offset + descriptor.metadataLength) index.bindings.val record.block.message).mapError
    (BatchError.mk descriptor.offset)

/-- Read by record-footer ordinal. A selected record body is independent of
other record bodies, including any earlier failure. -/
def Index.readBatchAt {limits : Limits} {input : KBytes} (index : Index limits input) (n : Nat) :
    Except BatchError (Option Batch) :=
  index.records[n]?.mapM index.readRecord

/-- Observe the record-footer order through the first failing body. The
completed batch count identifies the footer ordinal of that failure. -/
def Index.observe {limits : Limits} {input : KBytes} (index : Index limits input) : Observation :=
  let (batches, failure) := File.Internal.observePrefix index.readRecord index.records
  ⟨batches, failure⟩

end Silmaril.Formats.Arrow.Dictionary.File.Mixed
