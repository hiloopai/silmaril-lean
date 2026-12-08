module

/-! # Lossless relations over a generic plaintext

A lossless relation relates stored bytes to the plaintexts they denote. Stored
forms always use the repository's fixed byte representation `Bytes`. The
plaintext type `α` is a parameter: byte codecs take `α := Bytes`
(`Lossless.Extension`), while other carriers (rows, records, values) reuse the
same definitions.

The convention is stored-first, `R stored x`, matching `Extension`.

- `Lawful` (right uniqueness): a stored form denotes at most one plaintext.
  One plaintext may have many stored forms. No decidable equality is needed.
- `Compatible R S`: no stored form admitted by both denotes different
  plaintexts.
- `Covers R P`: every plaintext satisfying `P` has a stored form.
  `EncodableWithin R size N` covers the plaintexts of size at most `N`, and
  `EncodableUpTo` is its byte-length instance.

Relations form a complete lattice under pointwise inclusion (Mathlib's `Pi`
instances). Lawfulness is not closed under that lattice's joins; `Rel/Thms`
states exactly which operations preserve it. -/

@[expose] public section

namespace Silmaril.Formats.Compression.Lossless

universe u

/-- The fixed byte representation of stored forms. -/
abbrev Bytes := List UInt8

/-- Stored bytes related to the plaintexts they denote. -/
abbrev Rel (α : Type u) := Bytes → α → Prop

namespace Rel

variable {α : Type u}

/-- Right-unique: each stored form denotes at most one plaintext. -/
def RightUnique (R : Rel α) : Prop :=
  ∀ {x y : α} {stored : Bytes}, R stored x → R stored y → x = y

/-- Lossless denotation: right uniqueness from stored to plain. -/
abbrev Lawful (R : Rel α) : Prop := R.RightUnique

/-- No stored form admitted by both relations denotes different plaintexts. -/
def Compatible (R S : Rel α) : Prop :=
  ∀ {x y : α} {stored : Bytes}, R stored x → S stored y → x = y

/-- Every plaintext satisfying `P` has some stored form. -/
def Covers (R : Rel α) (P : α → Prop) : Prop := ∀ x, P x → ∃ stored, R stored x

/-- Every plaintext of size at most `N` has some stored form. -/
def EncodableWithin (R : Rel α) (size : α → Nat) (N : Nat) : Prop :=
  R.Covers fun x => size x ≤ N

/-- Byte plaintexts: every plaintext of length at most `N` has some stored form. -/
def EncodableUpTo (R : Rel Bytes) (N : Nat) : Prop := R.EncodableWithin List.length N

/-- The identity byte codec. -/
def identity : Rel Bytes := fun stored plain => plain = stored

/-- Encode with `R`, then encode the intermediate bytes with `C`. -/
def andThen (R : Rel α) (C : Rel Bytes) : Rel α := fun stored x => ∃ mid, C stored mid ∧ R mid x

/-- Every plaintext has some stored form. -/
def Total (R : Rel α) : Prop := ∀ x, ∃ stored, R stored x

end Rel

end Silmaril.Formats.Compression.Lossless
