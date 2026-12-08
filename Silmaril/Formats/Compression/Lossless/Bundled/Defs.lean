module

public import Silmaril.Formats.Compression.Lossless.Rel.Thms
public import Silmaril.Formats.Compression.Lossless.Reindex.Thms

/-! # `Lossless α`: bundled lawful lossless relations

`Lossless α` is the public type of lossless codes with plaintexts in `α`: a
relation from stored bytes to plaintexts together with its lawfulness, so that
each stored form denotes at most one plaintext. One plaintext may still have
many stored forms.

It is a semantic tag for compression, not a synonym for parsers. The category
of such codes is compared with the category of unambiguous whole-input byte
parsers separately, by an explicit isomorphism.

The unbundled layer (`Rel`, `Rel.Lawful`) remains available. Operations here
keep lawfulness by construction:

- `ofLe`: any relation below a lawful one;
- `bot`: the empty code;
- `inf`: the meet with any relation;
- `sup`: the join of two compatible codes;
- `push`: pushforward along any plaintext map.

`Lossless α` is ordered by inclusion of relations. -/

@[expose] public section

namespace Silmaril.Formats.Compression

universe u v

/-- A lawful lossless code: stored bytes related to the plaintexts they denote,
at most one plaintext per stored form. -/
structure Lossless (α : Type u) where
  rel : Lossless.Rel α
  lawful : rel.Lawful

namespace Lossless

variable {α : Type u} {β : Type v}

/-- Codes are determined by their relations. -/
@[ext] theorem ext {L M : Lossless α} (h : L.rel = M.rel) : L = M := by
  cases L; cases M; cases h; rfl

/-- A relation below a lawful code is a lawful code. -/
def ofLe (L : Lossless α) (R : Rel α) (le : R ≤ L.rel) : Lossless α := ⟨R, lawful_of_le le L.lawful⟩

/-- The empty code. -/
def bot : Lossless α := ⟨⊥, bot_lawful⟩

/-- Restrict a code by any relation. -/
def inf (L : Lossless α) (R : Rel α) : Lossless α := ⟨L.rel ⊓ R, inf_lawful_left R L.lawful⟩

/-- The join of two compatible codes. -/
def sup (L M : Lossless α) (compatible : L.rel.Compatible M.rel) : Lossless α :=
  ⟨L.rel ⊔ M.rel, (sup_lawful_iff (R := L.rel) (S := M.rel) L.lawful M.lawful).mpr compatible⟩

/-- Push a code forward along any plaintext map. -/
def push (f : α → β) (L : Lossless α) : Lossless β := ⟨Rel.push f L.rel, Rel.push_lawful (R := L.rel) f L.lawful⟩

instance : PartialOrder (Lossless α) where
  le L M := L.rel ≤ M.rel
  le_refl L := le_refl L.rel
  le_trans _ _ _ h h' := le_trans h h'
  le_antisymm L M h h' := ext (le_antisymm h h')

end Lossless

end Silmaril.Formats.Compression
