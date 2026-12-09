module

public import Silmaril.Formats.Compression.Lossless.Per.Defs
import Silmaril.Proofs.Formats.Compression.Lossless.Per

/-! Laws of the induced byte PER.

- **PER laws.** `SamePlain` is symmetric, transitive for a lawful code, and
  reflexive exactly on accepted bytes. The setoid on accepted bytes is this
  relation.
- **Transport.** A plaintext map that keeps encodings on the same bytes
  carries the source PER into the target PER. If it is injective on realized
  plaintexts, the target PER also reflects back on bytes the source accepts.
- **Fixed carrier.** Extending a code by inclusion grows its domain and its
  PER. On bytes the smaller code already accepts, the relation is unchanged:
  new bytes can join an existing class, but existing classes never merge.
- **Without the identity.** Along a non-injective map, equality need not be
  reflected (`no_reflect`).
- **Parsers.** A code and its unambiguous whole-input parser have the same
  byte PER by definition, in both directions. The PER functor factors through
  `toParser`. -/

public section

namespace Silmaril.Formats.Compression.Lossless

open CategoryTheory

variable {α β : Type}

/-- Lawfulness is functionality of the encoding relation. -/
theorem Rel.lawful_iff_functional (R : Rel α) : R.Lawful ↔ Silmaril.EncRel.Functional (σ := Bytes) R := by
  apply Proofs.Formats.Compression.Lossless.Per.lawful_iff_functional

/-- `SamePlain` is the encoding relation's `same`. -/
theorem Rel.samePlain_eq_same (R : Rel α) : R.SamePlain = Silmaril.EncRel.same (σ := Bytes) R := rfl

/-- `SamePlain` is symmetric. -/
theorem Rel.samePlain_symm {R : Rel α} {b c : Bytes} (h : R.SamePlain b c) : R.SamePlain c b := by
  apply Proofs.Formats.Compression.Lossless.Per.samePlain_symm; assumption

/-- For a lawful code, `SamePlain` is transitive. -/
theorem Rel.samePlain_trans {R : Rel α} (lawful : R.Lawful) {b c d : Bytes} (h : R.SamePlain b c)
    (h' : R.SamePlain c d) : R.SamePlain b d :=
  Proofs.Formats.Compression.Lossless.Per.samePlain_trans (R := R) lawful h h'

/-- `SamePlain b b` exactly when `b` is accepted. -/
theorem Rel.samePlain_self_iff (R : Rel α) (b : Bytes) : R.SamePlain b b ↔ R.Accepts b := by
  apply Proofs.Formats.Compression.Lossless.Per.samePlain_self_iff

/-- The PER's domain is the accepted bytes. -/
theorem per_dom_iff (L : Lossless α) (b : Bytes) : L.per.Dom b ↔ L.rel.Accepts b := by
  apply Proofs.Formats.Compression.Lossless.Per.per_dom_iff

/-- The setoid on accepted bytes is `SamePlain`. -/
theorem setoid_r_iff (L : Lossless α) (b c : {b : Bytes // L.rel.Accepts b}) :
    L.setoid b c ↔ L.rel.SamePlain b.1 c.1 := by
  apply Proofs.Formats.Compression.Lossless.Per.setoid_r_iff

/-- A map keeping encodings on the same bytes carries `SamePlain` forward. -/
theorem Rel.samePlain_of_preserves {R : Rel α} {S : Rel β} {f : α → β} (preserves : Rel.Preserves f R S)
    {b c : Bytes} (h : R.SamePlain b c) : S.SamePlain b c := by
  apply Proofs.Formats.Compression.Lossless.Per.samePlain_of_preserves <;> assumption

/-- Injective on realized plaintexts: the target PER reflects on source-accepted bytes. -/
theorem Rel.samePlain_reflect {R : Rel α} {S : Rel β} (lawful : S.Lawful) {f : α → β}
    (preserves : Rel.Preserves f R S)
    (injective : ∀ x y, (∃ s, R s x) → (∃ s, R s y) → f x = f y → x = y)
    {b c : Bytes} (hb : R.Accepts b) (hc : R.Accepts c) (h : S.SamePlain b c) : R.SamePlain b c :=
  Proofs.Formats.Compression.Lossless.Per.samePlain_reflect (R := R) (S := S) lawful preserves injective hb hc h

/-- Inclusion grows the accepted bytes. -/
theorem Rel.accepts_mono {R S : Rel α} (le : R ≤ S) {b : Bytes} (h : R.Accepts b) : S.Accepts b := by
  apply Proofs.Formats.Compression.Lossless.Per.accepts_mono <;> assumption

/-- Inclusion grows the PER. -/
theorem Rel.samePlain_mono {R S : Rel α} (le : R ≤ S) {b c : Bytes} (h : R.SamePlain b c) : S.SamePlain b c := by
  apply Proofs.Formats.Compression.Lossless.Per.samePlain_mono <;> assumption

/-- On bytes the smaller code accepts, inclusion leaves the relation unchanged. -/
theorem Rel.samePlain_iff_of_le {R S : Rel α} (lawful : S.Lawful) (le : R ≤ S) {b c : Bytes}
    (hb : R.Accepts b) (hc : R.Accepts c) : S.SamePlain b c ↔ R.SamePlain b c :=
  Proofs.Formats.Compression.Lossless.Per.samePlain_iff_of_le (R := R) (S := S) lawful le hb hc

/-- Along a non-injective map, `SamePlain` need not be reflected. -/
theorem no_reflect :
    ∃ R : Rel Bool, R.Lawful ∧ Rel.Preserves (fun _ => ()) R (fun _ _ => True) ∧
      Rel.Lawful (fun _ _ => True : Rel Unit) ∧
      Rel.SamePlain (fun _ _ => True : Rel Unit) [0] [1] ∧ ¬ R.SamePlain [0] [1] :=
  ⟨_, Proofs.Formats.Compression.Lossless.Per.no_reflect⟩

/-- Every morphism includes its source PER in its target PER. -/
theorem per_le_of_hom {X Y : LawfulCoded.{0}} (f : X ⟶ Y) : X.code.per ≤ Y.code.per := by
  exact Proofs.Formats.Compression.Lossless.Per.per_le_of_hom f

/-- A code's parser has the code's byte PER. -/
theorem toParser_per (X : LawfulCoded.{0}) : (toParser.obj X).per = X.code.per := rfl

/-- A parser's same-result relation is its PER. -/
theorem WholeParser.per_rel (P : WholeParser.{0}) : P.per.rel = P.sameResult := rfl

/-- A parser's code has the parser's PER. -/
theorem ofParser_per (P : WholeParser.{0}) : (ofParser.obj P).code.per = P.per := rfl

/-- The PER functor factors through the parser comparison. -/
theorem toParser_perFunctor : toParser ⋙ WholeParser.perFunctor = perFunctor := rfl

/-- And conversely through `ofParser`. -/
theorem ofParser_perFunctor : ofParser ⋙ perFunctor = WholeParser.perFunctor := rfl

end Silmaril.Formats.Compression.Lossless
