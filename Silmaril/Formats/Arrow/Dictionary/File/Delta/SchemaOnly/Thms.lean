module

public import Silmaril.Formats.Arrow.Dictionary.File.Delta.SchemaOnly.Defs
import Silmaril.Formats.Arrow.FileReader.Thms
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Proofs.Formats.Arrow.Dictionary.File.Delta.SchemaOnly.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Delta

/-- The original footer declares the field and has empty dictionary and record vectors. -/
theorem SchemaOnlyIndex.footer_exact {limits : Limits} {input : KBytes} (index : SchemaOnlyIndex limits input) :
    (input.slice index.span.start index.span.length).toList =
      (input.toList.drop index.span.start).take index.span.length ∧
    readFileFooterWithoutBase limits.file.ipc (input.slice index.span.start index.span.length) =
      .ok (index.field, []) :=
  ⟨index.span.bytes_exact, index.footerRead⟩

/-- The embedded Schema declares the same field in its original metadata span. -/
theorem SchemaOnlyIndex.schema_exact {limits : Limits} {input : KBytes} (index : SchemaOnlyIndex limits input) :
    ∃ size, index.schemaEnd = 16 + size ∧
      EnvelopeWire limits.file.ipc input.toList 8 (.metadata size) ∧
      (input.slice 16 size).toList = (input.toList.drop 16).take size ∧
      Dictionary.readSchema limits.file.ipc (input.slice 16 size) = .ok index.field :=
  Proofs.Formats.Arrow.Dictionary.File.Delta.SchemaOnly.schema_exact index

/-- A checked modern EOS fills the entire space between Schema and footer. -/
theorem SchemaOnlyIndex.eos_exact {limits : Limits} {input : KBytes} (index : SchemaOnlyIndex limits input) :
    index.schemaEnd + 8 = index.span.start ∧ EnvelopeWire limits.file.ipc input.toList index.schemaEnd .eos :=
  ⟨index.fits, (readEnvelope_iff _ _ _ _ index.span.source).mp index.eosRead⟩

/-- A schema-only index exposes no dictionary, and every record lookup is absent. -/
theorem SchemaOnlyIndex.observe_empty {limits : Limits} {input : KBytes} (index : SchemaOnlyIndex limits input) :
    let opened := IndexOrSchemaOnly.schemaOnly index
    opened.field = index.field ∧ opened.dictionary = none ∧
      opened.observe = ⟨[], none⟩ ∧ ∀ n, opened.readBatchAt n = .ok none :=
  ⟨rfl, rfl, rfl, fun _ => rfl⟩

theorem readIndexOrSchemaOnly_indexed {limits : Limits} {input : KBytes} {index : Index limits input}
    (read : readIndex limits input = .ok index) :
    readIndexOrSchemaOnly limits input = .ok (.indexed index) :=
  Proofs.Formats.Arrow.Dictionary.File.Delta.SchemaOnly.indexed read

/-- A based-reader refusal outside the dictionary footer candidate is returned unchanged. -/
theorem readIndexOrSchemaOnly_refusal {limits : Limits} {input : KBytes} {cause : OpenError}
    (read : readIndex limits input = .error cause)
    (other : cause ≠ .file (.footer (.unsupported .dictionary))) :
    readIndexOrSchemaOnly limits input = .error cause :=
  Proofs.Formats.Arrow.Dictionary.File.Delta.SchemaOnly.refusal read other

namespace Internal

/-- A decoded record vector without a dictionary base fails at its first descriptor. -/
theorem checkSchemaOnly_missing_base {limits : Limits} {input : KBytes} {span : FileReader.FooterSpan input}
    {bound : input.len ≤ limits.file.wireBytes} {field : Field} {first : FileBlock} {rest : List FileBlock}
    (footer : readFileFooterWithoutBase limits.file.ipc (input.slice span.start span.length) =
      .ok (field, first :: rest)) :
    checkSchemaOnly limits input span bound (field, first :: rest) footer =
      .error (.block (.record 0) first.offset .missingDictionary) :=
  rfl

theorem checkSchemaOnly_layout_refusal {limits : Limits} {input : KBytes} {span : FileReader.FooterSpan input}
    {bound : input.len ≤ limits.file.wireBytes} {field : Field} {schemaEnd : Nat}
    (footer : readFileFooterWithoutBase limits.file.ipc (input.slice span.start span.length) = .ok (field, []))
    (schema : File.Internal.checkSchema limits.file input span.start field = .ok schemaEnd)
    (gap : schemaEnd + 8 ≠ span.start) :
    checkSchemaOnly limits input span bound (field, []) footer = .error (.eos schemaEnd (.malformed .trailingBytes)) :=
  Proofs.Formats.Arrow.Dictionary.File.Delta.SchemaOnly.layout_refusal footer schema gap

theorem checkSchemaOnly_eos_refusal {limits : Limits} {input : KBytes} {span : FileReader.FooterSpan input}
    {bound : input.len ≤ limits.file.wireBytes} {field : Field} {schemaEnd : Nat}
    (footer : readFileFooterWithoutBase limits.file.ipc (input.slice span.start span.length) = .ok (field, []))
    (schema : File.Internal.checkSchema limits.file input span.start field = .ok schemaEnd)
    (fits : schemaEnd + 8 = span.start) {cause : Arrow.Error}
    (eos : readEnvelope limits.file.ipc input schemaEnd = .error cause) :
    checkSchemaOnly limits input span bound (field, []) footer = .error (.eos schemaEnd cause) :=
  Proofs.Formats.Arrow.Dictionary.File.Delta.SchemaOnly.eos_refusal footer schema fits eos

end Internal

end Silmaril.Formats.Arrow.Dictionary.File.Delta
