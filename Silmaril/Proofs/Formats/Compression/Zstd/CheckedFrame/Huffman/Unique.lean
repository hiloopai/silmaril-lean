module

public import Silmaril.Formats.Compression.Zstd.CheckedFrame.Huffman.Defs

public section

/-! Frame-level determinacy of the dictionary-free Huffman frame relation,
relative to one open obligation: determinacy of a single compressed block
(`CompressedBlock.Huffman.BlockWire`). The magic, header, block chain, raw and
RLE blocks, output concatenation and trailer are proved here. -/

namespace Silmaril.Proofs.Formats.Compression.Zstd.CheckedFrame.Huffman.Unique

open Silmaril.Formats.Compression.Zstd
open Silmaril.Formats.Compression.Zstd.CheckedFrame
open Silmaril.Formats.Compression.Zstd.CheckedFrame.Huffman
open Silmaril.Formats.Compression.Zstd.Huffman
open CompressedBlock.Huffman (State)

abbrev BlockDeterminate (profile : TreeDescription.Limits) : Prop :=
  Task.CompressedBlockDeterminate profile

theorem append_split {α : Type} {body body' rest rest' : List α}
    (same : body ++ rest = body' ++ rest') (length : body.length = body'.length) :
    body = body' ∧ rest = rest' :=
  List.append_inj same length

theorem payload_cases {kind size : Nat} {body out : List UInt8}
    (wire : PayloadWire kind size body out) :
    (kind = 0 ∧ body.length = size ∧ out = body) ∨
      (kind = 1 ∧ ∃ byte, body = [byte] ∧ out = List.replicate size byte) ∨ kind = 2 := by
  cases wire with
  | raw data => exact .inl ⟨rfl, rfl, rfl⟩
  | rle count byte => exact .inr (.inl ⟨rfl, byte, rfl, rfl⟩)
  | compressed _ _ => exact .inr (.inr rfl)

/-- A raw or RLE payload (not kind 2) fixes its output and remainder. -/
theorem payload_unique {kind size : Nat} {body body' out out' rest rest' : List UInt8}
    (plain : kind ≠ 2) (same : body ++ rest = body' ++ rest')
    (wire : PayloadWire kind size body out) (wire' : PayloadWire kind size body' out') :
    out = out' ∧ rest = rest' := by
  rcases payload_cases wire with ⟨k, length, rfl⟩ | ⟨k, byte, rfl, rfl⟩ | k
  · rcases payload_cases wire' with ⟨_, length', rfl⟩ | ⟨k', _⟩ | k'
    · exact append_split same (length.trans length'.symm)
    · omega
    · omega
  · rcases payload_cases wire' with ⟨k', _⟩ | ⟨_, byte', rfl, rfl⟩ | k'
    · omega
    · simp only [List.singleton_append, List.cons.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      exact ⟨rfl, rfl⟩
    · omega
  · exact absurd k plain

/-- A raw or RLE block fixes its last flag, output and remainder. -/
theorem checkedBlock_unique {header : Header} {first second third : UInt8} {body : List UInt8}
    {last last' : Bool} {out out' rest rest' : List UInt8}
    (plain : (BlockHeader.ofBytes first second third).kind ≠ 2)
    (wire : CheckedFrame.BlockWire header (first :: second :: third :: body) last out rest)
    (wire' : CheckedFrame.BlockWire header (first :: second :: third :: body) last' out' rest') :
    last = last' ∧ out = out' ∧ rest = rest' := by
  obtain ⟨a, b, c, payload, input, isLast, _, _, payloadWire⟩ := wire
  obtain ⟨a', b', c', payload', input', isLast', _, _, payloadWire'⟩ := wire'
  simp only [List.cons.injEq] at input input'
  obtain ⟨rfl, rfl, rfl, input⟩ := input
  obtain ⟨rfl, rfl, rfl, input'⟩ := input'
  obtain ⟨outs, rests⟩ := payload_unique plain (input.symm.trans input') payloadWire payloadWire'
  exact ⟨isLast.trans isLast'.symm, outs, rests⟩

theorem blockWire_cases {profile : TreeDescription.Limits} {header : Header}
    {commands remaining : Nat} {prior : State profile} {input : List UInt8}
    {result : BlockResult profile} (wire : BlockWire header commands remaining prior input result) :
    ∃ first second third tail, input = first :: second :: third :: tail ∧
      (((BlockHeader.ofBytes first second third).kind ≠ 2 ∧ ∃ last out rest,
          CheckedFrame.BlockWire header input last out rest ∧
          result = ⟨last, out, rest, advancePlain prior header.windowSize out⟩) ∨
        ((BlockHeader.ofBytes first second third).kind = 2 ∧ ∃ body rest decoded,
          tail = body ++ rest ∧ body.length = (BlockHeader.ofBytes first second third).size ∧
          CompressedBlock.Huffman.BlockWire (Sequences.blockLimits header commands remaining)
            prior body decoded ∧
          result = ⟨(BlockHeader.ofBytes first second third).last, decoded.bytes, rest,
            decoded.next⟩)) := by
  cases wire with
  | plain kind checked _ => exact ⟨_, _, _, _, rfl, .inl ⟨kind, _, _, _, checked, rfl⟩⟩
  | compressed kind size _ _ decoded =>
    exact ⟨_, _, _, _, rfl, .inr ⟨kind, _, _, _, rfl, size, decoded, rfl⟩⟩

theorem blockWire_unique {profile : TreeDescription.Limits} (determinate : BlockDeterminate profile)
    {header : Header} {commands remaining : Nat} {prior : State profile} {input : List UInt8}
    {result result' : BlockResult profile}
    (wire : BlockWire header commands remaining prior input result)
    (wire' : BlockWire header commands remaining prior input result') : result = result' := by
  obtain ⟨f, s, t, tail, rfl, cases⟩ := blockWire_cases wire
  obtain ⟨f', s', t', tail', same, cases'⟩ := blockWire_cases wire'
  simp only [List.cons.injEq] at same
  obtain ⟨rfl, rfl, rfl, rfl⟩ := same
  rcases cases with ⟨kind, last, out, rest, checked, rfl⟩ | ⟨kind, body, rest, decoded, rfl, size,
    block, rfl⟩
  · rcases cases' with ⟨_, last', out', rest', checked', rfl⟩ | ⟨kind', _⟩
    · obtain ⟨rfl, rfl, rfl⟩ := checkedBlock_unique kind checked checked'
      rfl
    · exact absurd kind' kind
  · rcases cases' with ⟨kind', _⟩ | ⟨_, body', rest', decoded', same, size', block', rfl⟩
    · exact absurd kind kind'
    · obtain ⟨rfl, rfl⟩ := append_split same (size.trans size'.symm)
      rw [determinate _ _ _ _ _ block block']

theorem blocksWire_unique {profile : TreeDescription.Limits}
    (determinate : BlockDeterminate profile)
    {header : Header} {commands : Nat} :
    ∀ {remaining : Nat} {prior : State profile} {input : List UInt8}
      {chunks chunks' : List (List UInt8)} {trailer trailer' : List UInt8}
      {final final' : State profile},
      BlocksWire header commands remaining prior input chunks trailer final →
      BlocksWire header commands remaining prior input chunks' trailer' final' →
      chunks = chunks' ∧ trailer = trailer' ∧ final = final'
  | _, _, _, _, _, _, _, _, _, .last block isLast, .last block' _ => by
    rw [blockWire_unique determinate block block']; exact ⟨rfl, rfl, rfl⟩
  | _, _, _, _, _, _, _, _, _, .last block isLast, .next block' isLast' _ => by
    rw [blockWire_unique determinate block block', isLast'] at isLast; cases isLast
  | _, _, _, _, _, _, _, _, _, .next block isLast _, .last block' isLast' => by
    rw [blockWire_unique determinate block block', isLast'] at isLast; cases isLast
  | _, _, _, _, _, _, _, _, _, .next block _ rest, .next block' _ rest' => by
    have same := blockWire_unique determinate block block'
    subst same
    obtain ⟨rfl, rfl, rfl⟩ := blocksWire_unique determinate rest rest'
    exact ⟨rfl, rfl, rfl⟩

/-- Under compressed-block determinacy, a frame's output and header are
determined by its input bytes and limits. -/
theorem frameWire_unique {limits : Huffman.Limits}
    (determinate : BlockDeterminate limits.tree) {input output output' : List UInt8}
    {header header' : Header} (wire : FrameWire limits input output header)
    (wire' : FrameWire limits input output' header') : output = output' ∧ header = header' := by
  obtain ⟨frameData, blocks, chunks, trailer, final, rfl, parsed, _, chain, _, rfl, _, _⟩ := wire
  obtain ⟨frameData', blocks', chunks', trailer', final', same, parsed', _, chain', _, rfl, _, _⟩ :=
    wire'
  have frames : frameData = frameData' := List.append_cancel_left same
  subst frames
  rw [parsed] at parsed'
  simp only [Option.some.injEq, Prod.mk.injEq] at parsed'
  obtain ⟨rfl, rfl⟩ := parsed'
  obtain ⟨rfl, -, -⟩ := blocksWire_unique determinate chain chain'
  exact ⟨rfl, rfl⟩

end Silmaril.Proofs.Formats.Compression.Zstd.CheckedFrame.Huffman.Unique
