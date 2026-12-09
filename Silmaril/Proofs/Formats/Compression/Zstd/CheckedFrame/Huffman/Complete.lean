module

public import Silmaril.Formats.Compression.Zstd.CheckedFrame.Huffman.Defs
import Silmaril.Proofs.Formats.Compression.Zstd.CheckedFrame.Huffman.Unique
import Init.Omega

public section

/-! Completeness of the dictionary-free Huffman frame reader, relative to
`Task.CompressedBlockComplete`. -/

namespace Silmaril.Proofs.Formats.Compression.Zstd.CheckedFrame.Huffman.Complete

open Silmaril.Formats.Compression.Zstd
open Silmaril.Formats.Compression.Zstd.CheckedFrame
open Silmaril.Formats.Compression.Zstd.CheckedFrame.Huffman
open Silmaril.Formats.Compression.Zstd.Huffman
open CompressedBlock.Huffman (State)
open Silmaril.Proofs.Formats.Compression.Zstd.CheckedFrame.Huffman.Unique
  (payload_cases blockWire_cases)

theorem takeExact_complete {body rest : List UInt8} :
    CheckedFrame.Internal.takeExact body.length (body ++ rest) = .ok (body, rest) := by
  simp [CheckedFrame.Internal.takeExact, List.splitAt_eq]

/-- A raw or RLE block of the relation, within the output budget, is read
with its last flag, output and remainder. -/
theorem plainBlock_complete {header : Header} {remaining : Nat} {first second third : UInt8}
    {body : List UInt8} {last : Bool} {out rest : List UInt8}
    (plain : (BlockHeader.ofBytes first second third).kind ≠ 2)
    (wire : CheckedFrame.BlockWire header (first :: second :: third :: body) last out rest)
    (budget : out.length ≤ remaining) :
    CheckedFrame.Internal.readBlock header remaining (first :: second :: third :: body) =
      .ok (last, out, rest) := by
  obtain ⟨a, b, c, payload, input, isLast, sizeBound, _, payloadWire⟩ := wire
  simp only [List.cons.injEq] at input
  obtain ⟨rfl, rfl, rfl, rfl⟩ := input
  rcases payload_cases payloadWire with ⟨kind, length, rfl⟩ | ⟨kind, byte, rfl, rfl⟩ | kind
  · simp only [CheckedFrame.Internal.readBlock, isLast]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega),
      ite_eq_left kind, ← length, takeExact_complete]
    rfl
  · simp only [CheckedFrame.Internal.readBlock, isLast]
    simp only [List.length_replicate] at budget
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega),
      ite_eq_right (by omega)]
    rfl
  · exact absurd kind plain

theorem inputCapacity_blockLimits (header : Header) (commands remaining : Nat) :
    (Sequences.blockLimits header commands remaining).inputCapacity = blockMaximum header := by
  simp [Sequences.blockLimits, CompressedBlock.Limits.inputCapacity, blockMaximum]

theorem readBlock_complete {profile : TreeDescription.Limits}
    (complete : Task.CompressedBlockComplete profile) {header : Header}
    {commands remaining : Nat} {prior : State profile} {input : List UInt8}
    {result : BlockResult profile} (wire : BlockWire header commands remaining prior input result) :
    Huffman.Internal.readBlock header commands remaining prior input = .ok result := by
  cases wire with
  | plain kind checked budget =>
    simp only [Huffman.Internal.readBlock, ite_eq_right kind, Huffman.Internal.readPlain,
      plainBlock_complete kind checked budget, Except.mapError, bind, Except.bind, pure,
      Except.pure]
  | compressed kind size bound _ decoded =>
    rename_i first second third body rest decodedResult
    have read := complete _ _ _ _ decoded (by rw [inputCapacity_blockLimits]; exact bound)
    simp only [Huffman.Internal.readBlock, ite_eq_left kind]
    rw [ite_eq_right (by omega), ← size, takeExact_complete]
    simp only [Except.mapError, bind, Except.bind, read, pure, Except.pure]

/-- Every block consumes at least its three header bytes. -/
theorem blockWire_rest {profile : TreeDescription.Limits} {header : Header}
    {commands remaining : Nat} {prior : State profile} {input : List UInt8}
    {result : BlockResult profile} (wire : BlockWire header commands remaining prior input result) :
    result.rest.length + 3 ≤ input.length := by
  obtain ⟨f, s, t, tail, rfl, c⟩ := blockWire_cases wire
  rcases c with ⟨_, last, out, rest, checked, rfl⟩ | ⟨_, body, rest, decoded, rfl, _, _, rfl⟩
  · obtain ⟨a, b, c, payload, input, _⟩ := checked
    simp only [List.cons.injEq] at input
    obtain ⟨-, -, -, rfl⟩ := input
    simp
  · simp

theorem blocksWire_count {profile : TreeDescription.Limits} {header : Header} {commands : Nat} :
    ∀ {remaining : Nat} {prior : State profile} {input : List UInt8}
      {chunks : List (List UInt8)} {trailer : List UInt8} {final : State profile},
      BlocksWire header commands remaining prior input chunks trailer final →
      3 * chunks.length ≤ input.length
  | _, _, _, _, _, _, .last block _ => by
    have := blockWire_rest block; simp; omega
  | _, _, _, _, _, _, .next block _ rest => by
    have := blockWire_rest block
    have := blocksWire_count rest
    simp; omega

theorem readBlocks_complete {profile : TreeDescription.Limits}
    (complete : Task.CompressedBlockComplete profile) {header : Header} {commands : Nat} :
    ∀ {remaining : Nat} {prior : State profile} {input : List UInt8}
      {chunks : List (List UInt8)} {trailer : List UInt8} {final : State profile}
      (fuel : Nat) (acc : List (List UInt8)),
      BlocksWire header commands remaining prior input chunks trailer final →
      chunks.length ≤ fuel →
      Huffman.Internal.readBlocks header commands fuel remaining prior input acc =
        .ok (acc.reverse ++ chunks, trailer)
  | _, _, _, _, _, _, 0, _, .last _ _, fuel => by simp at fuel
  | _, _, _, _, _, _, 0, _, .next _ _ _, fuel => by simp at fuel
  | _, _, _, _, _, _, fuel + 1, acc, .last block isLast, _ => by
    simp only [Huffman.Internal.readBlocks, readBlock_complete complete block, bind, Except.bind,
      isLast, ite_true, pure, Except.pure, List.reverse_cons]
  | _, _, _, _, _, _, fuel + 1, acc, .next block isLast rest, bound => by
    rename_i result
    have tail := readBlocks_complete complete fuel (result.bytes :: acc) rest
      (by simp at bound; omega)
    simp only [Huffman.Internal.readBlocks, readBlock_complete complete block, bind, Except.bind,
      isLast, Bool.false_eq_true, ite_false, tail, List.reverse_cons, List.append_assoc,
      List.singleton_append]

theorem parseHeader_rest {data rest : List UInt8} {header : Header}
    (parsed : parseHeader data = some (header, rest)) : rest.length ≤ data.length := by
  cases data with
  | nil => simp [parseHeader] at parsed
  | cons fhd tail =>
    simp only [parseHeader] at parsed
    split at parsed
    · simp at parsed
    · split at parsed
      · simp at parsed
      · rename_i wd r1 window
        split at parsed
        · simp at parsed
        · simp only [Option.some.injEq, Prod.mk.injEq] at parsed
          obtain ⟨-, rfl⟩ := parsed
          have r1Short : r1.length ≤ tail.length := by
            split at window
            · simp only [Option.some.injEq, Prod.mk.injEq] at window
              obtain ⟨-, rfl⟩ := window; exact Nat.le_refl _
            · split at window
              · simp only [Option.some.injEq, Prod.mk.injEq] at window
                obtain ⟨-, rfl⟩ := window; simp
              · simp at window
          simp only [List.length_drop, List.length_cons]
          omega

theorem checksum_length (out : List UInt8) : (contentChecksum out).length = 4 := rfl

theorem takeExact_whole {bytes : List UInt8} {n : Nat} (length : bytes.length = n) :
    CheckedFrame.Internal.takeExact n bytes = .ok (bytes, []) := by
  subst length
  have h := takeExact_complete (body := bytes) (rest := [])
  rw [List.append_nil] at h
  exact h

theorem finish_checked {header : Header} {out cs : List UInt8} (len : cs.length = 4)
    (sizes : (header.contentSize.any (· ≠ out.length)) = false) (hc : header.checksum = true)
    (agree : cs = contentChecksum out) :
    CheckedFrame.Internal.finish header out cs = .ok out := by
  simp only [CheckedFrame.Internal.finish]
  split
  · rename_i h; rw [sizes] at h; cases h
  · rw [takeExact_whole len]
    simp only [bind, Except.bind]
    split
    · rename_i h; exact absurd agree h
    · rfl

theorem finish_complete {header : Header} {out trailer : List UInt8}
    (contentSize : ∀ n, header.contentSize = some n → out.length = n)
    (trailerExact : trailer = (if header.checksum then contentChecksum out else [])) :
    CheckedFrame.Internal.finish header out trailer = .ok out := by
  have sizes : (header.contentSize.any (· ≠ out.length)) = false := by
    cases h : header.contentSize with
    | none => rfl
    | some n => simp [contentSize n h]
  cases hc : header.checksum with
  | false =>
    simp only [hc] at trailerExact
    subst trailerExact
    simp only [CheckedFrame.Internal.finish]
    split
    · rename_i h; rw [sizes] at h; cases h
    · simp only [hc]
      rfl
  | true =>
    simp only [hc, ite_true] at trailerExact
    subst trailerExact
    exact finish_checked (checksum_length out) sizes hc rfl

theorem openFrame_complete {limits : CheckedFrame.Limits} {frameData blocks : List UInt8}
    {header : Header} (parsed : parseHeader frameData = some (header, blocks))
    (noDictionary : header.dictionaryId = 0)
    (inputBound : (magic ++ frameData).length ≤ limits.input)
    (windowBound : header.windowSize ≤ limits.window) :
    CheckedFrame.Internal.openFrame limits (magic ++ frameData) =
      .ok ((magic ++ frameData).length, header, blocks) := by
  have four : magic.length = 4 := rfl
  have take := takeExact_complete (body := magic) (rest := frameData)
  rw [four] at take
  unfold CheckedFrame.Internal.openFrame
  rw [ite_eq_right (by omega)]
  simp [take, parsed, noDictionary, Nat.not_lt.mpr windowBound, bind, Except.bind, pure,
    Except.pure]

/-- Reader completeness for one frame, relative to compressed-block reader
completeness. The reader-specific bounds are the frame input limit and the
window limit, which `FrameWire` does not mention. -/
theorem decode_complete {limits : Huffman.Limits}
    (complete : Task.CompressedBlockComplete limits.tree) {input output : List UInt8}
    {header : Header} (wire : FrameWire limits input output header)
    (inputBound : input.length ≤ limits.frame.input)
    (windowBound : header.windowSize ≤ limits.frame.window) :
    Huffman.decode limits input = .ok output := by
  obtain ⟨frameData, blocks, chunks, trailer, final, rfl, parsed, noDictionary, chain, _, rfl,
    contentSize, trailerExact⟩ := wire
  have opened := openFrame_complete parsed noDictionary inputBound windowBound
  have count := blocksWire_count chain
  have short := parseHeader_rest parsed
  have read := readBlocks_complete complete ((magic ++ frameData).length / 3) [] chain
    (by simp only [List.length_append] at *; have : magic.length = 4 := rfl; omega)
  simp only [Huffman.decode, opened, Except.mapError, bind, Except.bind, read,
    List.reverse_nil, List.nil_append, finish_complete contentSize trailerExact]

end Silmaril.Proofs.Formats.Compression.Zstd.CheckedFrame.Huffman.Complete
