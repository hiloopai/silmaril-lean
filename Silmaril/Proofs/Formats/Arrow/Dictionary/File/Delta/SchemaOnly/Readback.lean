module

public import Silmaril.Formats.Arrow.Dictionary.File.Delta.SchemaOnly.Defs
import Silmaril.Formats.Arrow.Framing.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.File.Delta.SchemaOnly

open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.Dictionary
open Silmaril.Formats.Arrow.Dictionary.File.Delta

private theorem schema_read {limits : File.Limits} {input : KBytes} {footerStart schemaEnd : Nat}
    {field : Dictionary.Field}
    (success : File.Internal.checkSchema limits input footerStart field = .ok schemaEnd) :
    ∃ size, schemaEnd = 16 + size ∧ readEnvelope limits.ipc input 8 = .ok (.metadata size) ∧
      Dictionary.readSchema limits.ipc (input.slice 16 size) = .ok field := by
  simp only [File.Internal.checkSchema, File.Internal.checkSchemaWith] at success
  cases envelope : readEnvelope limits.ipc input 8 with
  | error cause => simp [envelope, Except.mapError, Bind.bind, Except.bind] at success
  | ok kind =>
    cases kind with
    | eos => simp [envelope, Except.mapError, Bind.bind, Except.bind] at success
    | metadata size =>
      by_cases truncated : 16 + size + 8 > footerStart
      · simp [envelope, truncated, Except.mapError, Bind.bind, Except.bind] at success
      cases decoded : Dictionary.readSchema limits.ipc (input.slice 16 size) with
      | error cause => simp [envelope, truncated, decoded, Except.mapError, Bind.bind, Except.bind] at success
      | ok observed =>
        by_cases agrees : observed = field
        · simp [envelope, truncated, decoded, agrees, Except.mapError, Bind.bind, Except.bind,
            Pure.pure, Except.pure] at success
          exact ⟨size, success.symm, rfl, agrees ▸ decoded⟩
        · simp [envelope, truncated, decoded, agrees, Except.mapError, Bind.bind, Except.bind] at success

theorem schema_exact {limits : File.Delta.Limits} {input : KBytes} (index : SchemaOnlyIndex limits input) :
    ∃ size, index.schemaEnd = 16 + size ∧
      EnvelopeWire limits.file.ipc input.toList 8 (.metadata size) ∧
      (input.slice 16 size).toList = (input.toList.drop 16).take size ∧
      Dictionary.readSchema limits.file.ipc (input.slice 16 size) = .ok index.field := by
  obtain ⟨size, ends, envelope, schema⟩ := schema_read index.schemaRead
  exact ⟨size, ends, (readEnvelope_iff _ _ _ _ index.span.source).mp envelope,
    metadata_exact index.span.source envelope, schema⟩

theorem indexed {limits : File.Delta.Limits} {input : KBytes} {index : Index limits input}
    (read : readIndex limits input = .ok index) :
    readIndexOrSchemaOnly limits input = .ok (.indexed index) := by
  unfold readIndex at read
  unfold readIndexOrSchemaOnly
  cases opened : File.Internal.openFooter limits.file input with
  | error cause => simp [opened, Except.mapError, Bind.bind, Except.bind] at read
  | ok checked =>
    rcases checked with ⟨span, bound⟩
    simp only [opened, Except.mapError, Bind.bind, Except.bind] at read ⊢
    rw [read]
    rfl

theorem refusal {limits : File.Delta.Limits} {input : KBytes} {cause : OpenError}
    (read : readIndex limits input = .error cause)
    (other : cause ≠ .file (.footer (.unsupported .dictionary))) :
    readIndexOrSchemaOnly limits input = .error cause := by
  unfold readIndex at read
  unfold readIndexOrSchemaOnly
  cases opened : File.Internal.openFooter limits.file input with
  | error original =>
    simp [opened, Except.mapError, Bind.bind, Except.bind] at read ⊢
    exact read
  | ok checked =>
    rcases checked with ⟨span, bound⟩
    simp only [opened, Except.mapError, Bind.bind, Except.bind] at read ⊢
    simp only [read, other, ite_false]
    rfl

theorem layout_refusal {limits : File.Delta.Limits} {input : KBytes} {span : FileReader.FooterSpan input}
    {bound : input.len ≤ limits.file.wireBytes} {field : Dictionary.Field} {schemaEnd : Nat}
    (footer : readFileFooterWithoutBase limits.file.ipc (input.slice span.start span.length) = .ok (field, []))
    (schema : File.Internal.checkSchema limits.file input span.start field = .ok schemaEnd)
    (gap : schemaEnd + 8 ≠ span.start) :
    Internal.checkSchemaOnly limits input span bound (field, []) footer =
      .error (.eos schemaEnd (.malformed .trailingBytes)) := by
  simp only [Internal.checkSchemaOnly]
  split
  · simp_all
  · rename_i observed checked
    have : observed = schemaEnd := Except.ok.inj (checked.symm.trans schema)
    subst observed
    simp [gap]

theorem eos_refusal {limits : File.Delta.Limits} {input : KBytes} {span : FileReader.FooterSpan input}
    {bound : input.len ≤ limits.file.wireBytes} {field : Dictionary.Field} {schemaEnd : Nat}
    (footer : readFileFooterWithoutBase limits.file.ipc (input.slice span.start span.length) = .ok (field, []))
    (schema : File.Internal.checkSchema limits.file input span.start field = .ok schemaEnd)
    (fits : schemaEnd + 8 = span.start) {cause : Silmaril.Formats.Arrow.Error}
    (eos : readEnvelope limits.file.ipc input schemaEnd = .error cause) :
    Internal.checkSchemaOnly limits input span bound (field, []) footer = .error (.eos schemaEnd cause) := by
  simp only [Internal.checkSchemaOnly]
  split
  · simp_all
  · rename_i observed checked
    have : observed = schemaEnd := Except.ok.inj (checked.symm.trans schema)
    subst observed
    simp only [fits, dite_true]
    split <;> simp_all

end Silmaril.Proofs.Formats.Arrow.Dictionary.File.Delta.SchemaOnly
