module

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

/-- A search tree of labelled, inclusive Unicode code point intervals. -/
inductive ScalarIntervalTree (α : Type) where
  | empty
  | interval (first last : Nat) (label : α) (left right : ScalarIntervalTree α)

/-- Each subtree lies within its half-open bounds. This separates the two
subtrees from the middle interval and checks that every interval is ordered. -/
def ScalarIntervalTree.WellFormed {α : Type} (lower upper : Nat) : ScalarIntervalTree α → Prop
  | .empty => True
  | .interval first last _ left right =>
    lower ≤ first ∧ first ≤ last ∧ last < upper ∧
      left.WellFormed lower first ∧ right.WellFormed (last + 1) upper

instance instDecidableWellFormed {α : Type} (lower upper : Nat) (ranges : ScalarIntervalTree α) :
    Decidable (ranges.WellFormed lower upper) :=
  match ranges with
  | .empty => isTrue True.intro
  | .interval first last _ left right =>
    haveI := instDecidableWellFormed lower first left
    haveI := instDecidableWellFormed (last + 1) upper right
    inferInstanceAs (Decidable (lower ≤ first ∧ first ≤ last ∧ last < upper ∧
      left.WellFormed lower first ∧ right.WellFormed (last + 1) upper))

/-- Unordered membership in any interval with the given label. -/
def ScalarIntervalTree.HasLabel {α : Type} (code : Nat) (value : α) : ScalarIntervalTree α → Prop
  | .empty => False
  | .interval first last label left right =>
    (first ≤ code ∧ code ≤ last ∧ label = value) ∨ left.HasLabel code value ∨ right.HasLabel code value

def ScalarIntervalTree.lookup {α : Type} (code : Nat) : ScalarIntervalTree α → Option α
  | .empty => none
  | .interval first last label left right =>
    if code < first then left.lookup code
    else if last < code then right.lookup code
    else some label

abbrev ScalarRanges := ScalarIntervalTree Unit

namespace ScalarRanges

@[match_pattern] abbrev empty : ScalarRanges := ScalarIntervalTree.empty

@[match_pattern] abbrev node (first last : Nat) (left right : ScalarRanges) : ScalarRanges :=
  .interval first last () left right

abbrev WellFormed (lower upper : Nat) (ranges : ScalarRanges) : Prop :=
  ScalarIntervalTree.WellFormed lower upper ranges

def Covers (code : Nat) (ranges : ScalarRanges) : Prop := ranges.HasLabel code ()

def contains (code : Nat) (ranges : ScalarRanges) : Bool := (ranges.lookup code).isSome

end ScalarRanges

end Silmaril.Languages.Starlark.Functions.Builtins
