module

public import Silmaril.Formats.Compression.Zstd.Huffman.LiteralState.Defs
import Silmaril.Proofs.Formats.Compression.Zstd.Huffman.LiteralState.Unique
import Silmaril.Proofs.Formats.Compression.Zstd.Huffman.LiteralSection.Complete
import Silmaril.Formats.Compression.Zstd.Huffman.TreeDescription.Thms
import Init.Omega

public section

/-! Completeness of one literal-section step: raw, RLE, new-tree and
treeless sections. -/

namespace Silmaril.Proofs.Formats.Compression.Zstd.Huffman.LiteralState.Complete

open Silmaril.Formats.Compression.Zstd
open Silmaril.Formats.Compression.Zstd.Huffman
open Silmaril.Proofs.Formats.Compression.Zstd.Huffman.LiteralState.Unique
  (sizeWire_cases literalsWire_cases)
open LiteralBlock (SizeWire)

theorem readSize_complete {first : UInt8} {headerTail rest : List UInt8} {size : Nat}
    (wire : SizeWire (first :: headerTail) size) :
    LiteralBlock.Internal.readSize first (headerTail ++ rest) = .ok (size, rest) ∧
      LiteralBlock.Internal.sizeBytes first = headerTail.length + 1 := by
  obtain ⟨f, c⟩ := sizeWire_cases wire
  rcases c with ⟨h, bit, rfl⟩ | ⟨second, h, bits, rfl⟩ | ⟨second, third, h, bits, rfl⟩ <;>
    simp only [List.cons.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
  · have one : first.toNat / 4 % 4 ≠ 1 := by omega
    have three : first.toNat / 4 % 4 ≠ 3 := by omega
    simp [LiteralBlock.Internal.readSize, LiteralBlock.Internal.sizeBytes, one, three]
  · simp [LiteralBlock.Internal.readSize, LiteralBlock.Internal.sizeBytes, bits]
  · have one : first.toNat / 4 % 4 ≠ 1 := by omega
    simp [LiteralBlock.Internal.readSize, LiteralBlock.Internal.sizeBytes, bits]

/-- A raw or RLE literal prefix of the relation is read, under the caller's
input and output caps. -/
theorem readPlain_complete {inputLimit outputLimit : Nat} {input : List UInt8}
    {parsed : LiteralBlock.Prefix} (wire : parsed.Wire input)
    (outputCap : parsed.literals.size ≤ outputLimit) (inputCap : parsed.consumed ≤ inputLimit) :
    LiteralBlock.Internal.readPlain (some inputLimit) outputLimit input = .ok parsed := by
  obtain ⟨literals, bytes, split, consumed⟩ := wire
  obtain ⟨first, headerTail, c⟩ := literalsWire_cases literals
  obtain ⟨l, n, r⟩ := parsed
  simp only at outputCap inputCap split consumed c ⊢
  rcases c with ⟨payload, kind, size, rfl, rfl⟩ | ⟨byte, count, kind, size, rfl, rfl⟩
  · obtain ⟨readSize, sizeBytes⟩ := readSize_complete (rest := payload ++ r) size
    have bytesEq : bytes = first :: (headerTail ++ payload) := by
      have h : (first :: (headerTail ++ payload)) ++ r = bytes ++ r := by rw [← split]; simp
      exact (List.append_cancel_right h).symm
    subst bytesEq
    simp only [LiteralBlock.Literals.size] at outputCap
    simp only [List.length_cons, List.length_append] at consumed
    have out : ¬ outputLimit < payload.length := by omega
    have inp : ¬ inputLimit < headerTail.length + 1 + payload.length := by omega
    simp [LiteralBlock.Internal.readPlain, kind, readSize, sizeBytes, Except.mapError, bind,
      Except.bind, out, inp, List.splitAt_eq]
    omega
  · obtain ⟨readSize, sizeBytes⟩ := readSize_complete (rest := byte :: r) size
    have bytesEq : bytes = first :: (headerTail ++ [byte]) := by
      have h : (first :: (headerTail ++ [byte])) ++ r = bytes ++ r := by rw [← split]; simp
      exact (List.append_cancel_right h).symm
    subst bytesEq
    simp only [LiteralBlock.Literals.size] at outputCap
    simp only [List.length_cons, List.length_append] at consumed
    have out : ¬ outputLimit < count := by omega
    have inp : ¬ inputLimit < headerTail.length + 1 + 1 := by omega
    have two : first.toNat % 4 ≠ 2 := by omega
    have three : first.toNat % 4 ≠ 3 := by omega
    have zero : first.toNat % 4 ≠ 0 := by omega
    simp [LiteralBlock.Internal.readPlain, kind, readSize, sizeBytes, Except.mapError, bind,
      Except.bind, out, inp]
    omega

theorem readEnvelope_complete {limits : LiteralSection.Limits} {kind : Nat} {input : List UInt8}
    {part : LiteralSection.Envelope} (wire : part.Wire kind input)
    (inputCap : part.header.extent ≤ limits.inputCap)
    (outputCap : part.header.regenerated ≤ limits.outputCap) :
    ∃ first tail, input = first :: tail ∧ first.toNat % 4 = kind ∧
      LiteralState.Internal.readEnvelope limits first tail = .ok part := by
  obtain ⟨bytes, rfl, header, length⟩ := wire
  have kindOf := header
  obtain ⟨first, tail, rfl, isKind, _⟩ := kindOf
  obtain ⟨f, t, same, fields⟩ :=
    Proofs.Formats.Compression.Zstd.Huffman.LiteralSection.Complete.readFields_complete
      (rest := part.body ++ part.rest) header
  simp only [List.cons.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  refine ⟨first, tail ++ (part.body ++ part.rest), by simp, isKind, ?_⟩
  have cut := Proofs.Formats.Compression.Zstd.Huffman.LiteralSection.Complete.cutEnvelope_complete
    (rest := part.rest) length inputCap outputCap
  simp only [LiteralState.Internal.readEnvelope, fields, cut, bind, Except.bind]

theorem layout_of_read {profile : TreeDescription.Limits} {body : List UInt8}
    {description : TreeDescription.Prefix} {table : SingleStream.Table}
    (read : TreeDescription.readTable profile body = .ok (description, table)) :
    SingleStream.TableWire description.tree table :=
  (TreeDescription.readTable_sound read).2.2

/-- One literal-section step of the relation is read with the same result,
under the reader's caps on the consumed bytes and the regenerated size. -/
theorem read_complete {limits : LiteralSection.Limits} {prior : LiteralState.State limits.tree}
    {input : List UInt8} {result : LiteralState.Result limits.tree}
    (wire : LiteralState.Wire limits prior input result)
    (inputCap : result.consumed ≤ limits.inputCap)
    (outputCap : result.literals.size ≤ limits.outputCap) :
    LiteralState.read limits prior input = .ok result := by
  cases wire with
  | plain parsed =>
    obtain ⟨first, headerTail, c⟩ := literalsWire_cases parsed.1
    have plain := readPlain_complete (inputLimit := limits.inputCap)
      (outputLimit := limits.outputCap) parsed outputCap inputCap
    rcases c with ⟨_, kind, _, split, _⟩ | ⟨_, _, kind, _, split, _⟩ <;>
    · rw [split] at plain ⊢
      have small : first.toNat % 4 < 2 := by omega
      simp only [LiteralState.read, small, ite_true, LiteralBlock.parseLiteralsBounded, plain,
        Except.mapError, bind, Except.bind, pure, Except.pure]
  | newTree part read restLength streams length installed =>
    obtain ⟨first, tail, rfl, kind, envelope⟩ := readEnvelope_complete part inputCap
      (by simp only [LiteralBlock.Literals.size] at outputCap; omega)
    have extent := inputCap
    simp only at extent
    have decoded :=
      Proofs.Formats.Compression.Zstd.Huffman.LiteralSection.Complete.readStreams_complete
        (limits := limits) (layout_of_read read) streams (by
        simp only [LiteralSection.Header.extent] at extent; omega)
      (by simp only [LiteralBlock.Literals.size] at outputCap; omega)
    simp only [LiteralState.read, kind, ite_false, envelope, ite_true,
      Except.mapError, bind, Except.bind, show ¬ (2 : Nat) < 2 from by decide]
    unfold LiteralState.Internal.readNew
    split
    · rename_i reason h; rw [read] at h; cases h
    · rename_i h
      rw [read] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [decoded, Except.mapError, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq, LiteralState.Result.mk.injEq, true_and]
      exact LiteralState.State.ext_table ((LiteralState.Internal.install_table _).trans
        installed.symm)
  | treeless part held streams length =>
    obtain ⟨first, tail, rfl, kind, envelope⟩ := readEnvelope_complete part inputCap
      (by simp only [LiteralBlock.Literals.size] at outputCap; omega)
    have extent := inputCap
    simp only at extent
    obtain ⟨body, description, checked⟩ := prior.provenance _ held
    have decoded :=
      Proofs.Formats.Compression.Zstd.Huffman.LiteralSection.Complete.readStreams_complete
        (limits := limits) (layout_of_read checked) streams (by
        simp only [LiteralSection.Header.extent] at extent; omega)
      (by simp only [LiteralBlock.Literals.size] at outputCap; omega)
    simp only [LiteralState.read, kind, ite_false, envelope, Except.mapError, bind, Except.bind,
      show ¬ (3 : Nat) < 2 from by decide, show ¬ (3 : Nat) = 2 from by decide]
    unfold LiteralState.Internal.readTreeless
    rw [held]
    simp only [decoded, Except.mapError, bind, Except.bind, pure, Except.pure]

end Silmaril.Proofs.Formats.Compression.Zstd.Huffman.LiteralState.Complete
