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

/-- Take the first `n` tokens using tree-guided traversal (avoids walking disjoint subtrees). -/
def take (tokens : KTokens τ) (n : Nat) : KTokens τ :=
  ofList (tokens.val.windowAcc 0 n [])

/-- Drop the first `n` tokens using tree-guided traversal.  Offset is clamped to `size`. -/
def drop (tokens : KTokens τ) (n : Nat) : KTokens τ :=
  let clamped := min n tokens.size
  ofList (tokens.val.windowAcc clamped (tokens.size - clamped) [])

/-- Split at token offset `n`: `(take n, drop n)`.
    Both halves are built in a single pair of traversals. -/
def splitAt (tokens : KTokens τ) (n : Nat) : KTokens τ × KTokens τ :=
  let clamped := min n tokens.size
  (ofList (tokens.val.windowAcc 0 clamped []),
   ofList (tokens.val.windowAcc clamped (tokens.size - clamped) []))

/-- Replace tokens at [offset, offset+count) with `replacement`.
    Repacks: collects prefix, replacement list, and suffix via tree traversal,
    then rebuilds a canonical tree.  Arbitrary splits always repack. -/
def splice (tokens : KTokens τ) (offset count : Nat) (replacement : KTokens τ) : KTokens τ :=
  let sz  := tokens.size
  let off := min offset sz
  let lim := min (off + count) sz
  let pre := tokens.val.windowAcc 0 off []
  let suf := tokens.val.windowAcc lim (sz - lim) []
  ofList (pre ++ replacement.toList ++ suf)

end KTokens
end Silmaril
