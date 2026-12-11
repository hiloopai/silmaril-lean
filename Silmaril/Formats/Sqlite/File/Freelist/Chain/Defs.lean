module

public import Silmaril.Formats.Sqlite.File.Freelist.Trunk.Defs

/-! # Ordered SQLite freelists

[SQLite §1.5](https://www.sqlite.org/fileformat.html#the_freelist).
The existing `Freelist` is the projection consumed by ownership checks.
The chain witness records which leaf entries belong to each trunk.
-/

@[expose] public section
namespace Silmaril.Formats.Sqlite.File.Freelist

/-- One list per role in traversal order. This concatenation groups by role. -/
def pages (fl : Freelist) : List Nat := fl.trunks ++ fl.leaves

/-- Membership forgets order, multiplicities and roles. -/
def members (fl : Freelist) : Set Nat := {p | p ∈ fl.pages}

def prepend (number : Nat) (t : FreelistTrunk) (rest : Freelist) : Freelist :=
  ⟨number :: rest.trunks, t.leaves.toList ++ rest.leaves⟩

/-- A finite chain must reach the zero link. Leaf pages need no content read. -/
inductive Chain (atTrunk : Nat → FreelistTrunk → Prop) : Nat → Freelist → Prop
  | done : Chain atTrunk 0 ⟨[], []⟩
  | link {number : Nat} {t : FreelistTrunk} {rest : Freelist} :
      number ≠ 0 → atTrunk number t → Chain atTrunk t.next rest →
      Chain atTrunk number (prepend number t rest)

/-- Complete freelist relative to a local trunk relation. Global ownership
against other roles is a separate check. -/
def Valid (atTrunk : Nat → FreelistTrunk → Prop) (first count : Nat) (fl : Freelist) : Prop :=
  Chain atTrunk first fl ∧ fl.pages.Nodup ∧ fl.pages.length = count

end Silmaril.Formats.Sqlite.File.Freelist
