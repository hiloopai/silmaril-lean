module

public import Silmaril.Formats.Arrow.StreamConcat.Defs
import Silmaril.Formats.Arrow.StreamWriter.Thms
import Silmaril.Formats.Arrow.Writer.Extent.Thms
import Silmaril.Formats.Arrow.Writer.Rows.Thms
import Init.Data.List.Monadic
import Init.Omega

public section

namespace Silmaril.Proofs.Formats.Arrow.StreamConcat

open Silmaril.Formats Silmaril.Formats.Arrow Silmaril.Formats.Arrow.StreamConcat

private theorem emitRecord_size {limits : ObservationLimits} {fields : List Field}
    {input : Writer.BatchInput} {wire : KBytes}
    (written : StreamWriter.emitRecord limits fields input = .ok wire) :
    wire.len = recordBytes fields input := by
  by_cases schema : input.fields = fields
  · cases batch : Writer.emitBatch limits input with
    | error cause =>
      simp [StreamWriter.emitRecord, schema, batch, Bind.bind, Except.bind] at written
    | ok frame =>
      simp only [StreamWriter.emitRecord, schema, ne_self_iff_false, ite_false, batch,
        Bind.bind, Except.bind] at written
      have count := frame.layout.1.trans (congrArg List.length schema)
      have buffers := frame.layout.2.1.trans (congrArg (fun fields =>
        (fields.map (·.type.bufferCount)).sum) schema)
      have extent := (StreamWriter.emitFrame_exact written).2.1
      simpa only [recordBytes, MetadataWriter.wireSize, count, buffers, Writer.emitBatch_bodySize batch]
        using extent
  · simp [StreamWriter.emitRecord, schema, Bind.bind, Except.bind] at written

private theorem records_size {limits : ObservationLimits} {fields : List Field}
    {inputs : List Writer.BatchInput} {pieces : List KBytes}
    (written : inputs.mapM (StreamWriter.emitRecord limits fields) = .ok pieces) :
    (pieces.foldr (· ++ ·) StreamWriter.eos).len = (inputs.map (recordBytes fields)).sum + 8 := by
  induction inputs generalizing pieces with
  | nil =>
    have empty : pieces = [] := by simpa [Pure.pure, Except.pure] using written.symm
    subst pieces
    rfl
  | cons input inputs ih =>
    cases first : StreamWriter.emitRecord limits fields input with
    | error cause => simp [List.mapM_cons, first, Bind.bind, Except.bind] at written
    | ok part =>
      cases rest : inputs.mapM (StreamWriter.emitRecord limits fields) with
      | error cause => simp [List.mapM_cons, first, rest, Bind.bind, Except.bind] at written
      | ok tail =>
        simp only [List.mapM_cons, first, rest, Bind.bind, Except.bind, Pure.pure, Except.pure,
          Except.ok.injEq] at written
        subst pieces
        change part.len + (tail.foldr (· ++ ·) StreamWriter.eos).len =
          recordBytes fields input + (inputs.map (recordBytes fields)).sum + 8
        rw [emitRecord_size first, ih rest]
        omega

theorem emit_size {limits : ObservationLimits} {fields : List Field}
    {inputs : List Writer.BatchInput} {wire : KBytes}
    (written : StreamWriter.emit limits fields inputs = .ok wire) :
    wire.len = wireBytes fields inputs := by
  by_cases cap : inputs.length > limits.ipc.batches
  · simp [StreamWriter.emit, cap, Bind.bind, Except.bind] at written
  cases total : Body.checkBudget limits fields.length (inputs.map (·.rowCount)).sum with
  | error cause => simp [StreamWriter.emit, cap, total, Bind.bind, Except.bind] at written
  | ok done =>
    cases done
    cases schema : StreamWriter.emitFrame limits.ipc ⟨.schema fields, 0⟩ KBytes.empty with
    | error cause => simp [StreamWriter.emit, cap, total, schema, Bind.bind, Except.bind] at written
    | ok front =>
      cases records : inputs.mapM (StreamWriter.emitRecord limits fields) with
      | error cause =>
        simp [StreamWriter.emit, cap, total, schema, records, Bind.bind, Except.bind] at written
      | ok pieces =>
        simp [StreamWriter.emit, cap, total, schema, records, Bind.bind, Except.bind,
          Pure.pure, Except.pure] at written
        subst wire
        have extent := (StreamWriter.emitFrame_exact schema).2.1
        change front.len + (pieces.foldr (· ++ ·) StreamWriter.eos).len = wireBytes fields inputs
        rw [extent, records_size records]
        simp [wireBytes, Nat.add_assoc]

private theorem packBatches_exact {limits : ObservationLimits} {fields : List Field}
    {batches : List (List Row)} {inputs : List Writer.BatchInput}
    (packed : batches.mapM (StreamConcat.Internal.packBatch limits fields) = .ok inputs) :
    inputs.map Writer.BatchInput.observe = batches := by
  induction batches generalizing inputs with
  | nil =>
    have empty : inputs = [] := by simpa [Pure.pure, Except.pure] using packed.symm
    subst inputs
    rfl
  | cons rows batches ih =>
    cases first : StreamConcat.Internal.packBatch limits fields rows with
    | error cause => simp [List.mapM_cons, first, Bind.bind, Except.bind] at packed
    | ok batch =>
      cases rest : batches.mapM (StreamConcat.Internal.packBatch limits fields) with
      | error cause => simp [List.mapM_cons, first, rest, Bind.bind, Except.bind] at packed
      | ok tail =>
        simp only [List.mapM_cons, first, rest, Bind.bind, Except.bind, Pure.pure, Except.pure,
          Except.ok.injEq] at packed
        subst inputs
        unfold StreamConcat.Internal.packBatch at first
        split at first
        · cases first
        · simp [(Writer.packRows_exact first).2, ih rest]

private theorem readBatches_eos (limits : Arrow.Limits) (wire : KBytes) (fields : List Field)
    {fuel offset : Nat} {before after : List (BatchFrame fields)}
    (read : Stream.readBatches limits wire fields fuel offset before = .ok after) :
    readEnvelope limits wire (wire.len - 8) = .ok .eos := by
  induction fuel generalizing offset before with
  | zero =>
    unfold Stream.readBatches at read
    cases env : readEnvelope limits wire offset with
    | error cause => simp [env, Bind.bind, Except.bind] at read
    | ok marker =>
      cases marker with
      | eos =>
        by_cases atEnd : offset + 8 = wire.len
        · rwa [show wire.len - 8 = offset by omega]
        · simp [env, atEnd, Bind.bind, Except.bind] at read
      | metadata size => simp [env, Bind.bind, Except.bind] at read
  | succ fuel ih =>
    unfold Stream.readBatches at read
    cases env : readEnvelope limits wire offset with
    | error cause => simp [env, Bind.bind, Except.bind] at read
    | ok marker =>
      cases marker with
      | eos =>
        by_cases atEnd : offset + 8 = wire.len
        · rwa [show wire.len - 8 = offset by omega]
        · simp [env, atEnd, Bind.bind, Except.bind] at read
      | metadata size =>
        cases msg : readMessage limits (wire.slice (offset + 8) size) with
        | error cause => simp [env, msg, Bind.bind, Except.bind] at read
        | ok message =>
          cases hdr : message.header with
          | schema _ => simp [env, msg, hdr, Bind.bind, Except.bind] at read
          | recordBatch metadata =>
            cases body : readBody limits wire (offset + 8 + size) message.bodyLength with
            | error cause => simp [env, msg, hdr, body, Bind.bind, Except.bind] at read
            | ok raw =>
              cases batch : validateBatch fields metadata raw with
              | error cause => simp [env, msg, hdr, body, batch, Bind.bind, Except.bind] at read
              | ok frame =>
                simp only [env, msg, hdr, body, batch, Bind.bind, Except.bind] at read
                exact ih read

private theorem readStream_eos {limits : Arrow.Limits} {wire : KBytes} {stream : Stream}
    (read : readStream limits wire = .ok stream) :
    readEnvelope limits wire (wire.len - 8) = .ok .eos := by
  unfold readStream at read
  by_cases wf : wire.wf = true
  · cases env : readEnvelope limits wire 0 with
    | error cause => simp [wf, env, Bind.bind, Except.bind] at read
    | ok marker =>
      cases marker with
      | eos => simp [wf, env, Bind.bind, Except.bind] at read
      | metadata size =>
        cases msg : readMessage limits (wire.slice 8 size) with
        | error cause => simp [wf, env, msg, Bind.bind, Except.bind] at read
        | ok message =>
          cases hdr : message.header with
          | recordBatch _ => simp [wf, env, msg, hdr, Bind.bind, Except.bind] at read
          | schema fields =>
            by_cases noBody : message.bodyLength = 0
            · cases batches : Stream.readBatches limits wire fields limits.batches (8 + size) [] with
              | error cause => simp [wf, env, msg, hdr, noBody, batches, Bind.bind, Except.bind] at read
              | ok frames => exact readBatches_eos limits wire fields batches
            · simp [wf, env, msg, hdr, noBody, Bind.bind, Except.bind] at read
  · simp [wf, Bind.bind, Except.bind] at read

private theorem checkOutput_bounds {limits : StreamConcat.Limits} {fields batches rows : Nat}
    (checked : StreamConcat.Internal.checkOutput limits fields batches rows = .ok ()) :
    batches ≤ limits.output.ipc.batches ∧ rows ≤ limits.output.totalRows ∧
      fields * rows ≤ limits.output.totalCells := by
  by_cases batchCap : batches > limits.output.ipc.batches
  · simp [StreamConcat.Internal.checkOutput, batchCap, Bind.bind, Except.bind] at checked
  by_cases fieldCap : fields > limits.output.ipc.fields
  · simp [StreamConcat.Internal.checkOutput, batchCap, fieldCap, Bind.bind, Except.bind] at checked
  by_cases rowCap : rows > limits.output.totalRows
  · simp [StreamConcat.Internal.checkOutput, Body.checkBudget, batchCap, fieldCap, rowCap,
      Except.mapError, Bind.bind, Except.bind] at checked
  by_cases cellCap : fields * rows > limits.output.totalCells
  · simp [StreamConcat.Internal.checkOutput, Body.checkBudget, batchCap, fieldCap, rowCap, cellCap,
      Except.mapError, Bind.bind, Except.bind] at checked
  exact ⟨Nat.le_of_not_gt batchCap, Nat.le_of_not_gt rowCap, Nat.le_of_not_gt cellCap⟩

private theorem output_exact {limits : StreamConcat.Limits} {left right : ObservedStream}
    {wire : KBytes} (written : StreamConcat.Internal.emit limits left right = .ok wire) :
    left.fields = right.fields ∧
    readRows limits.output wire = .ok ⟨left.fields, left.batches ++ right.batches⟩ ∧
    readEnvelope limits.output.ipc wire (wire.len - 8) = .ok .eos ∧
    (left.batches ++ right.batches).length ≤ limits.output.ipc.batches ∧
    ((left.batches ++ right.batches).flatten.length ≤ limits.output.totalRows) ∧
    left.fields.length * (left.batches ++ right.batches).flatten.length ≤ limits.output.totalCells ∧
    wire.len ≤ limits.outputBytes ∧
    structuralWork left.fields.length (left.batches.length + right.batches.length)
      ((left.batches ++ right.batches).flatten.length) + wire.len ≤ limits.work := by
  unfold StreamConcat.Internal.emit at written
  split at written
  · cases written
  rename_i equal
  let batchCount := left.batches.length + right.batches.length
  let rows := StreamConcat.Internal.rowCount left.batches + StreamConcat.Internal.rowCount right.batches
  cases budget : StreamConcat.Internal.checkOutput limits left.fields.length batchCount rows with
  | error cause =>
    simp [batchCount, rows, budget, Bind.bind, Except.bind] at written
  | ok done =>
    cases done
    have checked : StreamConcat.Internal.checkOutput limits left.fields.length
        (left.batches.length + right.batches.length)
        (StreamConcat.Internal.rowCount left.batches + StreamConcat.Internal.rowCount right.batches) =
        .ok () := budget
    simp only [checked, Bind.bind, Except.bind] at written
    cases packed : (left.batches ++ right.batches).mapM
        (StreamConcat.Internal.packBatch limits.output left.fields) with
    | error cause => simp [packed, Except.mapError] at written
    | ok inputs =>
      simp only [packed, Except.mapError] at written
      split at written
      · cases written
      rename_i byteCap
      split at written
      · cases written
      rename_i workCap
      cases emitted : StreamWriter.emit limits.output left.fields inputs with
      | error cause => simp [emitted] at written
      | ok output =>
        simp only [emitted, Except.ok.injEq] at written
        subst output
        have length := emit_size emitted
        obtain ⟨stream, physical, _, _, observed, _⟩ := StreamWriter.emit_roundtrip emitted
        have rowLength : (left.batches ++ right.batches).flatten.length = rows := by
          simp only [List.flatten_append, List.length_append, List.length_flatten, rows,
            StreamConcat.Internal.rowCount]
        obtain ⟨batchBound, rowBound, cellBound⟩ := checkOutput_bounds budget
        refine ⟨(by simpa using equal), ?_, readStream_eos physical, ?_, ?_, ?_, ?_, ?_⟩
        · simpa only [packBatches_exact packed] using observed
        · simpa only [List.length_append] using batchBound
        · rw [rowLength]
          exact rowBound
        · rw [rowLength]
          exact cellBound
        · rw [length]
          exact Nat.le_of_not_gt byteCap
        · simpa only [List.flatten_append, List.length_append, List.length_flatten,
            StreamConcat.Internal.rowCount, length] using Nat.le_of_not_gt workCap

theorem concat_readback {limits : StreamConcat.Limits} {left right wire : KBytes}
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
        ((first.batches ++ second.batches).flatten.length) + wire.len ≤ limits.work := by
  unfold concat at written
  cases l : readSource limits.left left with
  | error cause => simp [l, Except.mapError, Bind.bind, Except.bind] at written
  | ok first =>
    cases r : readSource limits.right right with
    | error cause => simp [l, r, Except.mapError, Bind.bind, Except.bind] at written
    | ok second =>
      exact ⟨first, second, rfl, rfl, output_exact (by simpa [l, r, Except.mapError, Bind.bind, Except.bind] using written)⟩

end Silmaril.Proofs.Formats.Arrow.StreamConcat
