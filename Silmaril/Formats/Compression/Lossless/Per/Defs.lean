module

public import Silmaril.Formats.Compression.Lossless.Parser.Defs
public import Silmaril.Formats.Compression.Lossless.Reindex.Defs
public import Silmaril.Formats.PER.Thms
public import Mathlib.CategoryTheory.Category.Preorder

/-! # The byte PER induced by a lossless code

Two stored byte strings are **the same plaintext** under `R` when some
plaintext is denoted by both: `R.SamePlain b c := ∃ x, R b x ∧ R c x`
(stored bytes first, as in `Rel`). This is the existing
`Silmaril.EncRel.same` of `R` read as an encoding relation, so no parallel PER
machinery is introduced:

- `SamePlain` is always symmetric, and transitive when `R` is lawful: the
  shared middle bytes denote one plaintext. A lawful relation is a functional
  `EncRel` (`Rel.lawful_iff_functional`), and `EncRel.Functional.same_trans`
  applies.
- `SamePlain b b` holds exactly when `R` accepts `b`, that is, when `b` has a
  plaintext (`Rel.Accepts`, which is `EncRel.Encodable`).
- `Lossless.per : Formats.PER Bytes` bundles it with the repository's PER
  laws. Its domain is the accepted bytes, and `Lossless.setoid` is the
  existing `EncRel.encSetoid` on the accepted-byte subtype.

The same-result PER of an unambiguous whole-input parser
(`WholeParser.sameResult`) is the same relation. Under `toParser` and
`ofParser` the two PERs are equal by definition. No runnable decoder is
assumed, and nothing is claimed about prefix or effectful parsers.

`perFunctor : LawfulCoded ⥤ Formats.PER Bytes` sends a code to its byte PER.
The target is ordered by inclusion. Every morphism keeps encodings on the same
bytes, so its source PER is included in its target PER. The functor factors
through `toParser`. -/

@[expose] public section

namespace Silmaril.Formats.Compression.Lossless

open CategoryTheory

variable {α : Type}

namespace Rel

/-- `R` accepts `b`: the stored bytes have a plaintext. -/
abbrev Accepts (R : Rel α) (b : Bytes) : Prop := Silmaril.EncRel.Encodable (σ := Bytes) R b

/-- `b` and `c` denote a common plaintext. -/
def SamePlain (R : Rel α) (b c : Bytes) : Prop := ∃ x, R b x ∧ R c x

end Rel

/-- The byte PER of a lawful code. -/
def per (L : Lossless α) : Formats.PER Bytes where
  rel := L.rel.SamePlain
  laws.symm := by rintro b c ⟨x, hb, hc⟩; exact ⟨x, hc, hb⟩
  laws.trans := by
    rintro b c d ⟨x, hb, hc⟩ ⟨y, hc', hd⟩
    exact ⟨x, hb, L.lawful hc' hc ▸ hd⟩

/-- Accepted bytes modulo the same plaintext: the existing `EncRel.encSetoid`. -/
def setoid (L : Lossless α) : Setoid {b : Bytes // L.rel.Accepts b} :=
  Silmaril.EncRel.encSetoid (σ := Bytes) L.rel

/-- Inputs with a common successful parse. -/
def WholeParser.sameResult (P : WholeParser.{0}) (b c : Bytes) : Prop := ∃ x, P.parses b x ∧ P.parses c x

/-- The same-result PER of an unambiguous whole-input parser. -/
def WholeParser.per (P : WholeParser.{0}) : Formats.PER Bytes := (ofParser.obj P).code.per

/-- Codes to byte PERs, ordered by inclusion. -/
def perFunctor : LawfulCoded.{0} ⥤ Formats.PER Bytes where
  obj X := X.code.per
  map f := homOfLE fun _ _ ⟨x, hb, hc⟩ =>
    ⟨(f : LawfulCoded.Hom _ _).map x, (f : LawfulCoded.Hom _ _).preserves _ _ hb,
      (f : LawfulCoded.Hom _ _).preserves _ _ hc⟩

/-- Parsers to same-result PERs, ordered by inclusion. -/
def WholeParser.perFunctor : WholeParser.{0} ⥤ Formats.PER Bytes := ofParser ⋙ Lossless.perFunctor

end Silmaril.Formats.Compression.Lossless
