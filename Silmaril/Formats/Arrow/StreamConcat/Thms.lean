module

public import Silmaril.Formats.Arrow.StreamConcat.Defs
import Silmaril.Proofs.Formats.Arrow.StreamConcat.Correctness

public section

namespace Silmaril.Formats.Arrow.StreamConcat

/-- Successful stock emission has the exact preflight wire length. -/
theorem emit_size {limits : ObservationLimits} {fields : List Field}
    {inputs : List Writer.BatchInput} {wire : KBytes}
    (written : StreamWriter.emit limits fields inputs = .ok wire) :
    wire.len = wireBytes fields inputs :=
  Proofs.Formats.Arrow.StreamConcat.emit_size written

/-- The first refusal in the left source takes precedence. -/
theorem concat_left_error {limits : Limits} {left right : KBytes} {cause : SourceError}
    (refused : readSource limits.left left = .error cause) :
    concat limits left right = .error (.left cause) := by
  simp [concat, refused, Except.mapError, Bind.bind, Except.bind]

/-- Once the left source is complete, a right refusal retains its exact cause. -/
theorem concat_right_error {limits : Limits} {left right : KBytes} {first : ObservedStream}
    {cause : SourceError} (accepted : readSource limits.left left = .ok first)
    (refused : readSource limits.right right = .error cause) :
    concat limits left right = .error (.right cause) := by
  simp [concat, accepted, refused, Except.mapError, Bind.bind, Except.bind]

/-- The complete sources and result agree on the ordered schema. The result
    contains each batch from the left, then each batch from the right, and ends
    at its EOS. The measured extent and charged work fit the aggregate caps. -/
theorem concat_readback {limits : Limits} {left right wire : KBytes}
    (written : concat limits left right = .ok wire) :
    ∃ first second,
      readSource limits.left left = .ok first ∧ readSource limits.right right = .ok second ∧
      first.fields = second.fields ∧
      readRows limits.output wire = .ok ⟨first.fields, first.batches ++ second.batches⟩ ∧
      readEnvelope limits.output.ipc wire (wire.len - 8) = .ok .eos ∧
      (first.batches ++ second.batches).length ≤ limits.output.ipc.batches ∧
      (first.batches ++ second.batches).flatten.length ≤ limits.output.totalRows ∧
      first.fields.length * (first.batches ++ second.batches).flatten.length ≤ limits.output.totalCells ∧
      wire.len ≤ limits.outputBytes ∧
      structuralWork first.fields.length (first.batches.length + second.batches.length)
        ((first.batches ++ second.batches).flatten.length) + wire.len ≤ limits.work :=
  Proofs.Formats.Arrow.StreamConcat.concat_readback written

/-- Collecting the exact output gives the ordered append of the two tables. -/
theorem concat_table_append {limits : Limits} {left right wire : KBytes}
    (written : concat limits left right = .ok wire) :
    ∃ first second,
      readSource limits.left left = .ok first ∧ readSource limits.right right = .ok second ∧
      ((readRows limits.output wire).map fun result => result.batches.flatten) =
        .ok (first.batches.flatten ++ second.batches.flatten) := by
  obtain ⟨first, second, l, r, _, result, _⟩ := concat_readback written
  exact ⟨first, second, l, r, by simp [result, Except.map, List.flatten_append]⟩

end Silmaril.Formats.Arrow.StreamConcat
