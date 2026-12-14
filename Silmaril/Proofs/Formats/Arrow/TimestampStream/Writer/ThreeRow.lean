module

public import Silmaril.Proofs.Formats.Arrow.TimestampStream.Writer.OneBatch

public section

namespace Silmaril.Proofs.Formats.Arrow.TimestampStream.Writer

open Silmaril.Formats.Arrow Silmaril.Formats.Arrow.TimestampStream.Writer

theorem emit_threeRow {binding : TimestampBatch.Binding} {schema : KBytes}
    (nullable : binding.nullable = true)
    (written : emitSchema {} binding = .ok schema)
    (wf : schema.wf = true) (xs : List (Option Int64)) (rows : xs.length = 3) :
    let column := xs.map (Option.map binding.metadata.decode)
    ∃ record : KBytes,
      let wire := schema ++ (record ++ StreamWriter.eos)
      record.len = 192 ∧ TimestampBatch.Writer.emitRecord {} binding column = .ok record ∧
      Internal.serialize {} binding [column] = .ok wire ∧
      TimestampStream.read {} wire = .ok ⟨binding, [column]⟩ ∧
      emit {} binding [column] = .ok wire := by
  obtain ⟨record, len, facts⟩ :=
    emit_oneBatch nullable written wf xs (by rw [rows]; decide)
  rw [rows] at len
  exact ⟨record, len, facts⟩

end Silmaril.Proofs.Formats.Arrow.TimestampStream.Writer
