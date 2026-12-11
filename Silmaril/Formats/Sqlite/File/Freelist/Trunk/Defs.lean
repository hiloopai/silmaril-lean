module

public import Silmaril.Formats.Sqlite.File.Image.Defs

/-! # SQLite freelist trunk profiles

[SQLite §1.5](https://www.sqlite.org/fileformat.html#the_freelist).
The existing `FreelistTrunk` is the unconstrained syntax. Its array retains
leaf order and determines the declared count in the wire relation. Unused
words, residual bytes and the reserved trailer are outside this projection.
-/

@[expose] public section
namespace Silmaril.Formats.Sqlite.File.FreelistTrunk

universe u

/-- Exact active words, in the usable prefix supplied by the caller. -/
def Wire {V : Type u} [View.Ops V] (page : V) (t : FreelistTrunk) : Prop :=
  View.readBE? page 0 4 = some t.next ∧
  View.readBE? page 4 4 = some t.leaves.size ∧
  ∀ i, i < t.leaves.size → View.readBE? page (8 + 4*i) 4 = t.leaves[i]?

/-- Page one, the lock page and pointer maps are excluded from both free roles. -/
def Eligible (h : Header) (count number : Nat) : Prop :=
  2 ≤ number ∧ number ≤ count ∧ number ≠ h.lockPage ∧ h.isPointerMapPage number = false

/-- Local reader guards. Nonzero links are checked for eligibility on the next
visit. Duplicates and cross-trunk role conflicts are checked by the chain. -/
def Local (h : Header) (count number : Nat) (t : FreelistTrunk) : Prop :=
  Eligible h count number ∧ t.next ≤ count ∧
    ∀ p ∈ t.leaves.toList, Eligible h count p ∧ p ≠ number

/-- Two control words followed by four-byte leaf IDs. -/
def Fits (usable : Nat) (t : FreelistTrunk) : Prop :=
  2 + t.leaves.size ≤ usable / 4
  deriving Decidable

abbrev Sized (usable : Nat) := {t : FreelistTrunk // Fits usable t}

/-- Current reader profile on an image. -/
def At (image : Image) (number : Nat) (t : FreelistTrunk) : Prop :=
  Local image.header image.pageCount number t ∧ Fits image.header.usableSize t ∧
    ∃ page, image.usablePage? number = some page ∧ Wire page t

/-- Modern SQLite writers avoid the last six integer slots in each trunk
array for compatibility with readers before SQLite 3.6.0. -/
def LegacyUnused (usable : Nat) (t : FreelistTrunk) : Prop :=
  2 + t.leaves.size + 6 ≤ usable / 4
  deriving Decidable

/-- The historical reader bug concerned nonzero words in these slots.
Leaving slots unused does not imply that their bytes read as zero. -/
def LegacyZero {V : Type u} [View.Ops V] (usablePage : V) : Prop :=
  let words := View.extent usablePage / 4
  8 ≤ words ∧ ∀ i, words - 6 ≤ i → i < words → View.readBE? usablePage (4*i) 4 = some 0

end Silmaril.Formats.Sqlite.File.FreelistTrunk
