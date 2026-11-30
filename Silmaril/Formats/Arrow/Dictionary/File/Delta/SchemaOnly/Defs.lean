module

public import Silmaril.Formats.Arrow.Dictionary.File.Delta.Defs

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Delta

/-- A bodyless dictionary Schema and modern EOS, followed by a footer
declaring the same field and containing no dictionary or record blocks. -/
structure SchemaOnlyIndex (limits : Limits) (input : KBytes) where
  wireBound : input.len ≤ limits.file.wireBytes
  span : FileReader.FooterSpan input
  field : Field
  footerRead : readFileFooterWithoutBase limits.file.ipc (input.slice span.start span.length) =
    .ok (field, [])
  schemaEnd : Nat
  schemaRead : File.Internal.checkSchema limits.file input span.start field = .ok schemaEnd
  fits : schemaEnd + 8 = span.start
  eosRead : readEnvelope limits.file.ipc input schemaEnd = .ok .eos

inductive IndexOrSchemaOnly (limits : Limits) (input : KBytes) where
  | indexed (index : Index limits input)
  | schemaOnly (index : SchemaOnlyIndex limits input)

namespace Internal

def checkSchemaOnly (limits : Limits) (input : KBytes) (span : FileReader.FooterSpan input)
    (wireBound : input.len ≤ limits.file.wireBytes) (footer : Field × List FileBlock)
    (footerRead : readFileFooterWithoutBase limits.file.ipc (input.slice span.start span.length) =
      .ok footer) : Except File.OpenError (SchemaOnlyIndex limits input) :=
  match footer with
  | (_, first :: _) => .error (.block (.record 0) first.offset .missingDictionary)
  | (field, []) =>
    match schemaRead : File.Internal.checkSchema limits.file input span.start field with
    | .error cause => .error cause
    | .ok schemaEnd =>
      if fits : schemaEnd + 8 = span.start then
        match eosRead : readEnvelope limits.file.ipc input schemaEnd with
        | .error cause => .error (.eos schemaEnd cause)
        | .ok (.metadata _) => .error (.eos schemaEnd (.malformed .trailingBytes))
        | .ok .eos => .ok ⟨wireBound, span, field, footerRead, schemaEnd, schemaRead, fits, eosRead⟩
      else
        .error (.eos schemaEnd (.malformed .trailingBytes))

end Internal

/-- Open the indexed delta profile or a dictionary Schema with no blocks.
The base-free footer is checked only when the based profile refuses its
dictionary declaration. Successful based reads and other errors pass through. -/
def readIndexOrSchemaOnly (limits : Limits) (input : KBytes) :
    Except OpenError (IndexOrSchemaOnly limits input) := do
  let ⟨span, wireBound⟩ ← (File.Internal.openFooter limits.file input).mapError .file
  match Internal.readIndexed limits input span wireBound with
  | .ok index => return .indexed index
  | .error cause =>
    if cause = .file (.footer (.unsupported .dictionary)) then
      match footerRead : readFileFooterWithoutBase limits.file.ipc (input.slice span.start span.length) with
      | .error cause => throw (.file (.footer cause))
      | .ok footer =>
        return .schemaOnly (← (Internal.checkSchemaOnly limits input span wireBound footer footerRead).mapError .file)
    else
      throw cause

def IndexOrSchemaOnly.field {limits : Limits} {input : KBytes} :
    IndexOrSchemaOnly limits input → Field
  | .indexed index => index.footer.field
  | .schemaOnly index => index.field

/-- The absence of a base is distinct from a loaded zero-entry dictionary. -/
def IndexOrSchemaOnly.dictionary {limits : Limits} {input : KBytes} :
    IndexOrSchemaOnly limits input → Option (Array (Option String))
  | .indexed index => some index.dictionary
  | .schemaOnly _ => none

def IndexOrSchemaOnly.readBatchAt {limits : Limits} {input : KBytes} :
    IndexOrSchemaOnly limits input → Nat → Except BatchError (Option Stream.Batch)
  | .indexed index, n => index.readBatchAt n
  | .schemaOnly _, _ => .ok none

def IndexOrSchemaOnly.observe {limits : Limits} {input : KBytes} :
    IndexOrSchemaOnly limits input → Observation
  | .indexed index => index.observe
  | .schemaOnly _ => ⟨[], none⟩

end Silmaril.Formats.Arrow.Dictionary.File.Delta
