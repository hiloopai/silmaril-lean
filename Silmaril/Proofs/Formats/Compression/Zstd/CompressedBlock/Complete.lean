module

public import Silmaril.Formats.Compression.Zstd.CompressedBlock.Complete.Defs
import Silmaril.Formats.Compression.Zstd.SequenceTables.Repeat.Thms
import Silmaril.Formats.Compression.Zstd.Huffman.LiteralState.Thms
import Init.Omega

public section

/-! Compressed-block reader completeness, reduced to the payload and
execution tasks. Literal and table-resolution completeness are proved. -/

namespace Silmaril.Proofs.Formats.Compression.Zstd.CompressedBlock.Complete

open Silmaril.Formats.Compression.Zstd
open Silmaril.Formats.Compression.Zstd.CompressedBlock

/-- The shared sequence stage accepts every sequence section of the relation,
given the two tasks and the execution bounds. -/
theorem execute_complete_of (payload : Task.PayloadComplete) (execute : Task.ExecuteComplete)
    {limits : Limits} {prior : State} {literals : LiteralBlock.Literals}
    {sequenceBytes : List UInt8} {result : Result}
    (wire : Internal.SequenceWire limits prior literals sequenceBytes result)
    (inputFits : sequenceBytes.length ≤ limits.inputCapacity)
    (outputFits : result.bytes.length ≤ limits.execution.capacity)
    (historyFits : prior.history.recent.size ≤ limits.window)
    (offsetsValid : prior.history.offsets.Valid) :
    Internal.execute limits prior literals sequenceBytes = .ok result := by
  obtain ⟨resolved, commands, emitted, suffix, offsets, sectionWire, update, payloadWire, countEq,
    countFits, runs, bytesEq, historyEq⟩ := wire
  have resolvedOk := SequenceTables.Repeat.resolve_complete (limits := limits.sequences)
    sectionWire update inputFits (by rw [← countEq]; exact countFits)
  have decoded := payload _ _ payloadWire
  have executed := execute limits.execution prior.history.recent literals.expand
    prior.history.offsets commands emitted suffix offsets runs historyFits offsetsValid
    (by rw [← bytesEq]; exact outputFits)
  obtain ⟨bytes, ⟨tables, history⟩⟩ := result
  simp only at bytesEq historyEq
  subst bytesEq historyEq
  simp [Internal.execute, resolvedOk, decoded, executed, Except.mapError, bind, Except.bind, pure,
    Except.pure]

/-- Compressed-block completeness with explicit execution bounds, from the
payload and execution tasks. -/
theorem compressedBlockCompleteBounded_of (payload : Task.PayloadComplete)
    (execute : Task.ExecuteComplete) (profile : Huffman.TreeDescription.Limits) :
    Task.CompressedBlockCompleteBounded profile := by
  intro limits prior body result wire inputFits outputFits historyFits offsetsValid
  obtain ⟨parsed, literalBytes, literalWire, bodyEq, consumedEq, consumedFits, _, sizeFits,
    nextEq, sequenceWire⟩ := wire
  have extent : Internal.checkExtent limits body.length body = .ok () := by
    have dropped : body.drop body.length = [] := List.drop_length
    simp [Internal.checkExtent, Nat.not_lt.mpr inputFits, dropped]
  have literalsOk := Huffman.LiteralState.read_complete literalWire
    (by simp only [Huffman.literalLimits,
      Huffman.LiteralSection.Limits.inputCap, Limits.inputCapacity] at *; omega)
    (by simp only [Huffman.literalLimits,
      Huffman.LiteralSection.Limits.outputCap, Limits.execution, Sequence.Limits.capacity]
        at *; omega)
  have restFits : parsed.rest.length ≤ limits.inputCapacity := by
    have := congrArg List.length bodyEq
    simp only [List.length_append] at this
    omega
  have executed := execute_complete_of payload execute sequenceWire restFits outputFits
    historyFits offsetsValid
  obtain ⟨bytes, ⟨literalState, blockState⟩⟩ := result
  simp only at nextEq
  subst nextEq
  simp [Huffman.decode, extent, literalsOk, executed, Except.mapError, bind, Except.bind, pure,
    Except.pure]

end Silmaril.Proofs.Formats.Compression.Zstd.CompressedBlock.Complete
