module

public import Silmaril.Formats.Compression.Zstd.CheckedFrame.Huffman.Defs
import Silmaril.Proofs.Formats.Compression.Zstd.CheckedFrame.Huffman.Complete
import Silmaril.Formats.Compression.Zstd.CompressedBlock.Complete.Thms
import Silmaril.Formats.Compression.Zstd.CompressedBlock.Thms
import Silmaril.Formats.Compression.Zstd.Sequence.Thms
import Silmaril.Formats.Compression.Zstd.CheckedFrame.Rle.Thms
import Init.Omega

public section

/-! Frame-reader completeness without the unbounded compressed-block task.

Along the block chain of `FrameWire`, every prior state has history within
the frame window and valid repeat offsets (`Invariant`). It holds for the
dictionary-free initial state and is preserved by raw, RLE and compressed
blocks. With it, and with the per-block output bound of the frame relation,
the bounded compressed-block completeness applies to every compressed block. -/

namespace Silmaril.Proofs.Formats.Compression.Zstd.CheckedFrame.Huffman.Bounded

open Silmaril.Formats.Compression.Zstd
open Silmaril.Formats.Compression.Zstd.CheckedFrame
open Silmaril.Formats.Compression.Zstd.CheckedFrame.Huffman
open Silmaril.Formats.Compression.Zstd.Huffman
open CompressedBlock.Huffman (State)
open Silmaril.Proofs.Formats.Compression.Zstd.CheckedFrame.Huffman.Complete
  (plainBlock_complete takeExact_complete inputCapacity_blockLimits blocksWire_count
    parseHeader_rest openFrame_complete finish_complete)

/-- The history fits the window and the repeat offsets are valid. -/
def Invariant {profile : TreeDescription.Limits} (window : Nat) (state : State profile) : Prop :=
  state.block.history.recent.size ≤ window ∧ state.block.history.offsets.Valid

theorem initial_invariant (profile : TreeDescription.Limits) (window : Nat) :
    Invariant window (State.initial profile) :=
  ⟨Nat.zero_le _, show Sequence.RepeatOffsets.initial.Valid by decide⟩

theorem blockWire_invariant {profile : TreeDescription.Limits} {header : Header}
    {commands remaining : Nat} {prior : State profile} {input : List UInt8}
    {result : BlockResult profile} (wire : BlockWire header commands remaining prior input result)
    (holds : Invariant header.windowSize prior) : Invariant header.windowSize result.next := by
  cases wire with
  | @plain first second third body out rest last _ _ _ =>
    obtain ⟨_, offsets, _, within⟩ := CompressedBlock.advancePlain_sound prior.block
      header.windowSize out
    exact ⟨within, offsets ▸ holds.2⟩
  | @compressed first second third body rest decodedResult _ _ _ _ decoded =>
    obtain ⟨_, _, _, _, _, _, _, _, _, sequenceWire⟩ := decoded
    obtain ⟨_, _, _, _, offsets, _, _, _, _, _, runs, _, history⟩ := sequenceWire
    obtain ⟨_, within, offsetsEq⟩ := CheckedFrame.Rle.advance_sound prior.block.history
      header.windowSize decodedResult.bytes offsets
    have history' : decodedResult.next.block.history =
        prior.block.history.advance header.windowSize decodedResult.bytes offsets := history
    refine ⟨?_, ?_⟩
    · show decodedResult.next.block.history.recent.size ≤ header.windowSize
      rw [history']; exact within
    · show decodedResult.next.block.history.offsets.Valid
      rw [history', offsetsEq]
      exact Sequence.Runs.next_valid runs holds.2

theorem capacity_blockLimits (header : Header) (commands remaining : Nat) :
    (Sequences.blockLimits header commands remaining).execution.capacity =
      min remaining (blockMaximum header) := by
  simp [Sequences.blockLimits, CompressedBlock.Limits.execution, Sequence.Limits.capacity,
    blockMaximum]

theorem readBlock_complete {profile : TreeDescription.Limits} {header : Header}
    {commands remaining : Nat} {prior : State profile} {input : List UInt8}
    {result : BlockResult profile} (wire : BlockWire header commands remaining prior input result)
    (holds : Invariant header.windowSize prior) :
    Huffman.Internal.readBlock header commands remaining prior input = .ok result := by
  cases wire with
  | plain kind checked budget =>
    simp only [Huffman.Internal.readBlock, ite_eq_right kind, Huffman.Internal.readPlain,
      plainBlock_complete kind checked budget, Except.mapError, bind, Except.bind, pure,
      Except.pure]
  | compressed kind size bound output decoded =>
    rename_i first second third body rest decodedResult
    have read := CompressedBlock.compressedBlockCompleteBounded profile _ prior body
      decodedResult decoded (by rw [inputCapacity_blockLimits]; exact bound)
      (by rw [capacity_blockLimits]; exact output) holds.1 holds.2
    simp only [Huffman.Internal.readBlock, ite_eq_left kind]
    rw [ite_eq_right (by omega), ← size, takeExact_complete]
    simp only [Except.mapError, bind, Except.bind, read, pure, Except.pure]

theorem readBlocks_complete {profile : TreeDescription.Limits} {header : Header}
    {commands : Nat} :
    ∀ {remaining : Nat} {prior : State profile} {input : List UInt8}
      {chunks : List (List UInt8)} {trailer : List UInt8} {final : State profile}
      (fuel : Nat) (acc : List (List UInt8)),
      BlocksWire header commands remaining prior input chunks trailer final →
      Invariant header.windowSize prior →
      chunks.length ≤ fuel →
      Huffman.Internal.readBlocks header commands fuel remaining prior input acc =
        .ok (acc.reverse ++ chunks, trailer)
  | _, _, _, _, _, _, 0, _, .last _ _, _, fuel => by simp at fuel
  | _, _, _, _, _, _, 0, _, .next _ _ _, _, fuel => by simp at fuel
  | _, _, _, _, _, _, fuel + 1, acc, .last block isLast, holds, _ => by
    simp only [Huffman.Internal.readBlocks, readBlock_complete block holds, bind, Except.bind,
      isLast, ite_true, pure, Except.pure, List.reverse_cons]
  | _, _, _, _, _, _, fuel + 1, acc, .next block isLast rest, holds, bound => by
    rename_i result
    have tail := readBlocks_complete fuel (result.bytes :: acc) rest
      (blockWire_invariant block holds) (by simp at bound; omega)
    simp only [Huffman.Internal.readBlocks, readBlock_complete block holds, bind, Except.bind,
      isLast, Bool.false_eq_true, ite_false, tail, List.reverse_cons, List.append_assoc,
      List.singleton_append]

/-- Frame-reader completeness on the dictionary-free Huffman profile, with no
compressed-block hypothesis. The reader-specific bounds are the frame input
limit and the window limit, which `FrameWire` does not mention. -/
theorem decode_complete {limits : Huffman.Limits} {input output : List UInt8}
    {header : Header} (wire : FrameWire limits input output header)
    (inputBound : input.length ≤ limits.frame.input)
    (windowBound : header.windowSize ≤ limits.frame.window) :
    Huffman.decode limits input = .ok output := by
  obtain ⟨frameData, blocks, chunks, trailer, final, rfl, parsed, noDictionary, chain, _, rfl,
    contentSize, trailerExact⟩ := wire
  have opened := openFrame_complete parsed noDictionary inputBound windowBound
  have count := blocksWire_count chain
  have short := parseHeader_rest parsed
  have read := readBlocks_complete ((magic ++ frameData).length / 3) [] chain
    (initial_invariant limits.tree header.windowSize)
    (by simp only [List.length_append] at *; have : magic.length = 4 := rfl; omega)
  simp only [Huffman.decode, opened, Except.mapError, bind, Except.bind, read,
    List.reverse_nil, List.nil_append, finish_complete contentSize trailerExact]

end Silmaril.Proofs.Formats.Compression.Zstd.CheckedFrame.Huffman.Bounded
