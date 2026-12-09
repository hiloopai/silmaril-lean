module

public import Silmaril.Formats.Tokenization.Vocabulary.Defs
public import Silmaril.Formats.Tokenization.Literal.Scanner.Defs

/-! # Relational byte segmentation

A parse witnesses a complete segmentation by nonempty ordinary spellings.
Full-key lookup also supports empty and special spellings. This relation gives
no priority to any segmentation and has no policy for special tokens.
-/

@[expose] public section

namespace Silmaril.Formats.Tokenization.Vocabulary

open Silmaril.Formats.Tokenization.Literal

structure Piece (Id : Type) where
  id : Id
  bytes : Bytes
  deriving DecidableEq, Repr

def Piece.map {Id Next : Type} (f : Id → Next) (piece : Piece Id) : Piece Next :=
  ⟨f piece.id, piece.bytes⟩

def Piece.toToken {Id : Type} (piece : Piece Id) : Scanner.Token UInt8 Id :=
  ⟨piece.bytes, .matched piece.id⟩

/-- Give pieces contiguous half-open byte intervals starting at the supplied offset. -/
def locate {Id : Type} (start : Nat) (pieces : List (Piece Id)) : List (Scanner.Located UInt8 Id) :=
  Scanner.locate start (pieces.map Piece.toToken)

/-- Retain the exact byte slices used to justify the token sequence. -/
def Compiled.Parse (v : Compiled) : Family (List (Piece v.Id)) :=
  lift fun piece bytes => bytes = piece.bytes ∧ bytes ≠ [] ∧ v.family .ordinary piece.id bytes

end Silmaril.Formats.Tokenization.Vocabulary

end
