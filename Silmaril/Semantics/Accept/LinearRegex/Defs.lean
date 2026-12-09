module

public import Init.Data.List

/-! # Boolean matching for concatenations of repeated character predicates

Rows tabulate acceptance of each suffix, including the empty suffix. Each piece
adds one right-to-left pass to a row: a repetition reads its own result at the
next suffix, not a search tree of possible splits. Characters need not be ASCII.
-/

@[expose] public section

namespace Silmaril.Accept.LinearRegex

inductive Count where
  | one | optional | star | plus
  deriving Repr, DecidableEq

structure Piece (α : Type) where
  accepts : α → Bool
  count : Count := .one

inductive Repeats {α : Type} (p : α → Bool) : List α → Prop where
  | nil : Repeats p []
  | cons {c : α} {cs : List α} : p c = true → Repeats p cs → Repeats p (c :: cs)

/-- The predicate for one piece, independent of the matcher. -/
def Piece.Matches {α : Type} (piece : Piece α) (word : List α) : Prop :=
  match piece.count with
  | .one => ∃ c, word = [c] ∧ piece.accepts c = true
  | .optional => word = [] ∨ ∃ c, word = [c] ∧ piece.accepts c = true
  | .star => Repeats piece.accepts word
  | .plus => word ≠ [] ∧ Repeats piece.accepts word

/-- Each piece consumes a consecutive word. An unanchored right edge permits
any residual suffix. -/
def Accepts {α : Type} (endAnchor : Bool) : List (Piece α) → List α → Prop
  | [], input => endAnchor = true → input = []
  | piece :: pieces, input => ∃ word tail, input = word ++ tail ∧
      piece.Matches word ∧ Accepts endAnchor pieces tail

/-- Initial acceptance followed by each symbol and acceptance **after** it. -/
abbrev Row (α : Type) := Bool × List (α × Bool)

variable {α : Type}

def base (endAnchor : Bool) : List α → Row α
  | [] => (true, [])
  | c :: cs => let (b, rest) := base endAnchor cs; (!endAnchor, (c, b) :: rest)

/-- Update one column at a time, from the right, sharing every suffix result. -/
def scan (p : Piece α) (here : Bool) : List (α × Bool) → Row α
  | [] => ((p.count == .star || p.count == .optional) && here, [])
  | (c, next) :: cs =>
    let (repeatNext, rest) := scan p next cs
    let step := p.accepts c
    let result := match p.count with
      | .one => step && next
      | .optional => here || (step && next)
      | .star => here || (step && repeatNext)
      | .plus => step && (next || repeatNext)
    (result, (c, repeatNext) :: rest)

def table (endAnchor : Bool) (pieces : List (Piece α)) (input : List α) : Row α :=
  pieces.foldr (fun p (b, cs) => scan p b cs) (base endAnchor input)

/-- An unanchored left edge is an implicit star over **all** symbols. -/
def searchPieces (startAnchor : Bool) (pieces : List (Piece α)) : List (Piece α) :=
  if startAnchor then pieces else ⟨fun _ => true, .star⟩ :: pieces

def search (startAnchor endAnchor : Bool) (pieces : List (Piece α)) (input : List α) : Bool :=
  (table endAnchor (searchPieces startAnchor pieces) input).1

end Silmaril.Accept.LinearRegex
