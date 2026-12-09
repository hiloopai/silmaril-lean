module

public import Silmaril.Formats.Tokenization.Defs
public import Init.Data.List.Control
public import Init.Data.UInt.Lemmas

/-! # Ordinary rank BPE on one byte piece

The exact spelling lookup returns the original `u32` rank, which is also the
ordinary token ID. Each iteration ranks adjacent concatenations, merges the
lowest rank at the leftmost eligible position, and finds candidates afresh.
`0xffffffff` is ineligible for merging because upstream uses it as a sentinel.
It remains a valid ID for a final spelling lookup or a whole-piece hit.

The reference takes a raw piece with boundaries already supplied by the caller.
The checked extensions return an empty token list for empty input and `none`
when a final spelling is missing. The ordinary decoder takes a separate ID
lookup. A catalog adapter must preserve the original IDs and their order,
including the sentinel, when projecting them to `UInt32`.

The reference follows tiktoken 0.12.0 at `97e49cbadd500b5cc9dbb51a486f0b42e6701bee`.
[`src/lib.rs`, merge loop and final lookup](https://github.com/openai/tiktoken/blob/97e49cbadd500b5cc9dbb51a486f0b42e6701bee/src/lib.rs#L15-L82)
and [ordinary piece lookup](https://github.com/openai/tiktoken/blob/97e49cbadd500b5cc9dbb51a486f0b42e6701bee/src/lib.rs#L232-L244).
-/

@[expose] public section

namespace Silmaril.Formats.Tokenization.BPE

/-- An exact lookup on ordinary byte spellings. -/
abbrev RankLookup := Bytes → Option UInt32

/-- An exact lookup on original ordinary token IDs. -/
abbrev ByteLookup := UInt32 → Option Bytes

structure Merge where
  index : Nat
  rank : UInt32
  deriving DecidableEq, Repr

/-- An adjacent concatenation is eligible when present and below the sentinel. -/
def pairRank? (ranks : RankLookup) (left right : Bytes) : Option UInt32 :=
  (ranks (left ++ right)).filter (· < 0xffffffff)

/-- The eligible rank at a zero-based pair index. -/
def rankAt? (ranks : RankLookup) : List Bytes → Nat → Option UInt32
  | left :: right :: _, 0 => pairRank? ranks left right
  | _ :: rest, i + 1 => rankAt? ranks rest i
  | _, _ => none

/-- Select the least eligible rank. A tail candidate wins only when strictly lower. -/
def chooseMerge? (ranks : RankLookup) : List Bytes → Option Merge
  | [] => none
  | left :: rest =>
    match rest with
    | [] => none
    | right :: _ =>
      match pairRank? ranks left right, chooseMerge? ranks rest with
      | none, tail => tail.map fun m => ⟨m.index + 1, m.rank⟩
      | some rank, some m => if m.rank < rank then some ⟨m.index + 1, m.rank⟩ else some ⟨0, rank⟩
      | some rank, none => some ⟨0, rank⟩
termination_by structural chunks => chunks

/-- Merge exactly the two chunks at the given pair index, when in bounds. -/
def mergeAt? : (chunks : List Bytes) → Nat → Option {next : List Bytes // next.length < chunks.length}
  | left :: right :: rest, 0 => some ⟨(left ++ right) :: rest, by simp⟩
  | head :: rest, i + 1 =>
    (mergeAt? rest i).map fun next => ⟨head :: next.val, by simpa using next.property⟩
  | _, _ => none

/-- Apply the chosen merge, with its strict chunk-count decrease. -/
def mergeStep? (ranks : RankLookup) (chunks : List Bytes) :
    Option {next : List Bytes // next.length < chunks.length} :=
  (chooseMerge? ranks chunks).bind fun m => mergeAt? chunks m.index

/-- Run ranked merges on a list of chunks until no merge applies. -/
@[no_expose] def mergeAll (ranks : RankLookup) (chunks : List Bytes) : List Bytes :=
  match mergeStep? ranks chunks with
  | none => chunks
  | some next => mergeAll ranks next.val
termination_by chunks.length
decreasing_by exact next.property

/-- Start with one chunk per input byte. -/
def segment (ranks : RankLookup) (piece : Bytes) : List Bytes :=
  mergeAll ranks (piece.map fun b => [b])

/-- Encode the final chunks of the merge loop by exact spelling lookup. -/
def encodeMerges? (ranks : RankLookup) (piece : Bytes) : Option (List UInt32) :=
  (segment ranks piece).mapM ranks

/-- The ordinary piece policy checks a whole-piece hit before running merges. -/
def encodePiece? (ranks : RankLookup) (piece : Bytes) : Option (List UInt32) :=
  match piece with
  | [] => some []
  | _ :: _ =>
    match ranks piece with
    | some rank => some [rank]
    | none => encodeMerges? ranks piece

/-- Decode by ordinary ID lookup and concatenate spellings in token order. -/
def decode? (spellings : ByteLookup) (ids : List UInt32) : Option Bytes :=
  (ids.mapM spellings).map List.flatten

end Silmaril.Formats.Tokenization.BPE
