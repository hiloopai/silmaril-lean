module

public import Silmaril.Formats.Tokenization.Vocabulary.Parse.Defs
import Silmaril.Formats.Tokenization.Vocabulary.Thms
import Silmaril.Formats.Tokenization.Literal.Scanner.Thms

public section

namespace Silmaril.Proofs.Formats.Tokenization.Vocabulary

open Silmaril.Formats.Tokenization
open Silmaril.Formats.Tokenization.Vocabulary
open Silmaril.Formats.Tokenization.Literal

theorem parse_iff {v : Compiled} {pieces : List (Piece v.Id)} {input : Bytes} :
    v.Parse pieces input ↔
      (∀ piece ∈ pieces, piece.bytes ≠ [] ∧ v.family .ordinary piece.id piece.bytes) ∧
      pieces.flatMap Piece.bytes = input := by
  induction pieces generalizing input with
  | nil => simp [Compiled.Parse, lift, eq_comm]
  | cons p ps ih =>
    change (∃ head tail, (head = p.bytes ∧ head ≠ [] ∧ v.family .ordinary p.id head) ∧
      v.Parse ps tail ∧ input = head ++ tail) ↔ _
    constructor
    · rintro ⟨_, tail, ⟨rfl, hp₁, hp₂⟩, rest, rfl⟩
      obtain ⟨valid, rfl⟩ := ih.mp rest
      exact ⟨fun piece h => (List.mem_cons.mp h).elim (fun he => he ▸ ⟨hp₁, hp₂⟩)
        (valid piece), rfl⟩
    · rintro ⟨valid, rfl⟩
      obtain ⟨hp₁, hp₂⟩ := valid p (List.mem_cons_self ..)
      exact ⟨p.bytes, _, ⟨rfl, hp₁, hp₂⟩,
        ih.mpr ⟨fun piece h => valid piece (List.mem_cons_of_mem _ h), rfl⟩, rfl⟩

theorem parse_embed {small large : Compiled} (h : small.Included large)
    {pieces : List (Piece small.Id)} {input : Bytes} (parsed : small.Parse pieces input) :
    large.Parse (pieces.map (Piece.map (Compiled.embed h))) input := by
  obtain ⟨valid, bytes⟩ := parse_iff.mp parsed
  apply parse_iff.mpr
  refine ⟨?_, by simpa [List.flatMap_map, Function.comp_def, Piece.map] using bytes⟩
  intro piece member
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp member
  obtain ⟨positive, spelling⟩ := valid p hp
  exact ⟨positive, (Compiled.decode?_embed h .ordinary p.id).trans spelling⟩

theorem locate_map {Id Next : Type} (f : Id → Next) (start : Nat) (pieces : List (Piece Id)) :
    locate start (pieces.map (Piece.map f)) =
      (locate start pieces).map (fun item => ⟨item.start, item.stop, item.token.map id f⟩) := by
  induction pieces generalizing start with
  | nil => rfl
  | cons piece pieces ih =>
    exact congrArg (fun tail =>
      ⟨start, start + piece.bytes.length, (piece.map f).toToken⟩ :: tail)
      (ih (start + piece.bytes.length))

theorem parse_slice {v : Compiled} {pieces : List (Piece v.Id)} {input : Bytes}
    (parsed : v.Parse pieces input) {start : Nat} {item : Scanner.Located UInt8 v.Id}
    (mem : item ∈ locate start pieces) :
    start ≤ item.start ∧ item.stop = item.start + item.token.lexeme.length ∧
      item.stop ≤ start + input.length ∧
      (input.drop (item.start - start)).take (item.stop - item.start) = item.token.lexeme := by
  have bytes := (parse_iff.mp parsed).2
  have exactSlice := Scanner.located_slice start (pieces.map Piece.toToken) item mem
  simpa [List.flatMap_map, Function.comp_def, Piece.toToken, bytes] using exactSlice

end Silmaril.Proofs.Formats.Tokenization.Vocabulary

end
