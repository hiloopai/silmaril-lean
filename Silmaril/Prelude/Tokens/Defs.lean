module

public import Silmaril.Prelude.ChunkSeq.Balanced.Thms

/-! # Kernel tokens

A token sequence with one token per tree node and cached token counts. Its logical order is
the in-order traversal of the left-packed tree. Windows use token offsets and truncate at the
end of the sequence. -/

@[expose] public section
namespace Silmaril

open ChunkSeq.Balanced

universe u

/-- A canonical left-packed sequence of tokens. -/
abbrev KTokens (τ : Type u) := Seq .left τ

namespace KTokens

variable {τ : Type u}

def ofList (items : List τ) : KTokens τ := Seq.ofList .left items

def toList (tokens : KTokens τ) : List τ := Seq.toList tokens

def empty : KTokens τ := ofList []

/-- The cached number of tokens. -/
def size (tokens : KTokens τ) : Nat := Seq.size tokens

def get? (tokens : KTokens τ) (index : Nat) : Option τ := Seq.get? tokens index

/-- Insert at the end of the sequence. -/
def push (tokens : KTokens τ) (token : τ) : KTokens τ := Seq.insert tokens token

/-- Append the right sequence one token at a time, reusing the left tree as the starting point. -/
def append (left right : KTokens τ) : KTokens τ := right.toList.foldl push left

instance : Append (KTokens τ) := ⟨append⟩

/-- Read up to `count` tokens starting at `offset`, then pack the result. -/
def slice (tokens : KTokens τ) (offset count : Nat) : KTokens τ :=
  ofList ((tokens.toList.drop offset).take count)

end KTokens
end Silmaril
