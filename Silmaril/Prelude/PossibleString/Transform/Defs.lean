module

public import Silmaril.Prelude.PossibleString.Basic

/-! # Set-valued string transforms

The three transforms in this module are defined on one cell at a time.  Their
point lifts take an explicit footprint, and leave cells outside that footprint
unchanged.
-/

@[expose] public section

open Classical
noncomputable section

namespace Silmaril.PossibleString

universe u

variable {α : Type u}

/-- A cell is deterministic when it has no more than one possible value. -/
def cellDeterministic (x : Set α) : Prop := x.Subsingleton

/-- Keep an empty or singleton cell and discard a genuinely ambiguous cell. -/
def determinize (x : Set α) : Set α := if x.Subsingleton then x else ∅

/-- Keep an empty or singleton cell and complete an ambiguous cell to the alphabet. -/
def topize (x : Set α) : Set α := if x.Subsingleton then x else Set.univ

/-- Complete an absent cell to the alphabet. -/
def totalize (x : Set α) : Set α := if x.Nonempty then x else Set.univ

abbrev D : Set α → Set α := determinize
abbrev T : Set α → Set α := topize
abbrev U : Set α → Set α := totalize

/-- Apply a cell transform on a footprint and preserve all other coordinates. -/
def guarded (footprint : Set Nat) (f : Set α → Set α) (p : Point α) : Point α :=
  fun i => if i ∈ footprint then f (p i) else p i

/-- Determinization on a footprint. -/
def determinizeOn (footprint : Set Nat) (p : Point α) : Point α :=
  guarded footprint determinize p

/-- Topization on a footprint. -/
def topizeOn (footprint : Set Nat) (p : Point α) : Point α :=
  guarded footprint topize p

/-- Totalization on a footprint. -/
def totalizeOn (footprint : Set Nat) (p : Point α) : Point α :=
  guarded footprint totalize p

/-- Apply a transform at every natural coordinate. -/
def all (f : Set α → Set α) (p : Point α) : Point α :=
  guarded Set.univ f p

abbrev determinizeAll : Point α → Point α := all determinize
abbrev topizeAll : Point α → Point α := all topize
abbrev totalizeAll : Point α → Point α := all totalize

abbrev DOn : Set Nat → Point α → Point α := determinizeOn
abbrev TOn : Set Nat → Point α → Point α := topizeOn
abbrev UOn : Set Nat → Point α → Point α := totalizeOn

end Silmaril.PossibleString
