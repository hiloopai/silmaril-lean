module

public import Silmaril.Formats.Arrow.Dictionary.File.Many.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Defs

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Signed

open Stream.Mixed.Signed (Batch)

abbrev Limits := Many.Limits
abbrev OpenError := Many.OpenError

structure BatchError where
  offset : Nat
  cause : Stream.Mixed.Signed.Error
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
  footer : SignedMixedFileFooter
  footerRead : readSignedMixedFileFooter limits.file.ipc (input.slice span.start span.length) = .ok footer
  layout : Many.Internal.LayoutFor readSignedMixedFields limits input span footer.fields
    footer.dictionaries footer.records
  frames : Many.Internal.Frames limits input footer.fields.length footer.dictionaries footer.records
  bindings : {bindings : List (Stream.Mixed.Signed.Internal.Binding frames.bases) //
    bindings.map Stream.Mixed.Signed.Internal.Binding.field = footer.fields}

def Index.bases {limits : Limits} {input : KBytes} (index : Index limits input) : Stream.Many.Bases :=
  index.frames.bases

def Index.records {limits : Limits} {input : KBytes} (index : Index limits input) :
    List (RecordBlock (Many.narrow limits index.footer.fields.length) input) :=
  index.frames.recordBlocks

/-- Open a flat, uncompressed V5 file with primitive value fields and
distinct Utf8 dictionaries with signed Int8/16/32/64 indices. Each ID
needs exactly one full base. -/
def readIndex (limits : Limits) (input : KBytes) : Except OpenError (Index limits input) := do
  let ⟨span, wireBound⟩ ← (File.Internal.openFooter limits.file input).mapError .file
  match footerRead : readSignedMixedFileFooter limits.file.ipc (input.slice span.start span.length) with
  | .error cause => throw (.file (.footer cause))
  | .ok footer =>
    let dictionaries := Stream.Mixed.Signed.dictionaryFields footer.fields
    let layout ← Many.Internal.checkLayoutFor readSignedMixedFields limits input span footer.fields
      dictionaries footer.dictionaries footer.records
    let frames ← Many.Internal.checkFramesWith limits input footer.fields.length
      (Stream.Mixed.Signed.rowWork footer.fields) dictionaries layout.work footer.dictionaries footer.records
    let bindings ← (Stream.Mixed.Signed.Internal.bindFields frames.bases footer.fields).mapError fun
      | .missingBase id => .missingBase id
      | _ => .file (.schema (.malformed .batchLayout))
    return ⟨wireBound, span, footer, footerRead, layout, frames, bindings⟩

def Index.readRecord {limits : Limits} {input : KBytes} (index : Index limits input)
    (record : RecordBlock (Many.narrow limits index.footer.fields.length) input) :
    Except BatchError Batch :=
  let descriptor := record.descriptor
  (Stream.Mixed.Signed.Internal.decodeRecord (Many.narrow limits index.footer.fields.length) input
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

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Signed
