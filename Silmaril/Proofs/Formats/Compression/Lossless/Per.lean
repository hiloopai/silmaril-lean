module

public import Silmaril.Formats.Compression.Lossless.Per.Defs

public section

namespace Silmaril.Proofs.Formats.Compression.Lossless.Per

open CategoryTheory
open Silmaril.Formats.Compression
open Silmaril.Formats.Compression.Lossless

variable {α β : Type}

theorem lawful_iff_functional (R : Rel α) : R.Lawful ↔ Silmaril.EncRel.Functional (σ := Bytes) R :=
  ⟨fun h _ _ _ hx hy => h hx hy, fun h _ _ _ hx hy => h hx hy⟩

theorem samePlain_eq_same (R : Rel α) : R.SamePlain = Silmaril.EncRel.same (σ := Bytes) R := rfl

theorem samePlain_symm {R : Rel α} {b c : Bytes} (h : R.SamePlain b c) : R.SamePlain c b :=
  Silmaril.EncRel.same_symm h

theorem samePlain_trans {R : Rel α} (lawful : R.Lawful) {b c d : Bytes} (h : R.SamePlain b c)
    (h' : R.SamePlain c d) : R.SamePlain b d :=
  ((lawful_iff_functional R).mp lawful).same_trans h h'

theorem samePlain_self_iff (R : Rel α) (b : Bytes) : R.SamePlain b b ↔ R.Accepts b :=
  Silmaril.EncRel.same_refl_iff

theorem per_dom_iff (L : Lossless α) (b : Bytes) : L.per.Dom b ↔ L.rel.Accepts b :=
  samePlain_self_iff L.rel b

theorem setoid_r_iff (L : Lossless α) (b c : {b : Bytes // L.rel.Accepts b}) :
    L.setoid b c ↔ L.rel.SamePlain b.1 c.1 := by
  show Silmaril.EncRel.per (σ := Bytes) L.rel b.1 c.1 ↔ _
  rw [((lawful_iff_functional L.rel).mp L.lawful).per_eq_same]
  rfl

theorem samePlain_of_preserves {R : Rel α} {S : Rel β} {f : α → β} (preserves : Rel.Preserves f R S)
    {b c : Bytes} (h : R.SamePlain b c) : S.SamePlain b c := by
  obtain ⟨x, hb, hc⟩ := h
  exact ⟨f x, preserves _ _ hb, preserves _ _ hc⟩

theorem samePlain_reflect {R : Rel α} {S : Rel β} (lawful : S.Lawful) {f : α → β}
    (preserves : Rel.Preserves f R S)
    (injective : ∀ x y, (∃ s, R s x) → (∃ s, R s y) → f x = f y → x = y)
    {b c : Bytes} (hb : R.Accepts b) (hc : R.Accepts c) (h : S.SamePlain b c) : R.SamePlain b c := by
  obtain ⟨x, hx⟩ := hb
  obtain ⟨y, hy⟩ := hc
  obtain ⟨z, hbz, hcz⟩ := h
  have ex : f x = z := lawful (preserves _ _ hx) hbz
  have ey : f y = z := lawful (preserves _ _ hy) hcz
  have same : x = y := injective x y ⟨b, hx⟩ ⟨c, hy⟩ (ex.trans ey.symm)
  subst same
  exact ⟨x, hx, hy⟩

theorem accepts_mono {R S : Rel α} (le : R ≤ S) {b : Bytes} (h : R.Accepts b) : S.Accepts b := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, le _ _ hx⟩

theorem samePlain_mono {R S : Rel α} (le : R ≤ S) {b c : Bytes} (h : R.SamePlain b c) : S.SamePlain b c :=
  samePlain_of_preserves (R := R) (S := S) (f := id) (fun _ _ hx => le _ _ hx) h

theorem samePlain_iff_of_le {R S : Rel α} (lawful : S.Lawful) (le : R ≤ S) {b c : Bytes}
    (hb : R.Accepts b) (hc : R.Accepts c) : S.SamePlain b c ↔ R.SamePlain b c :=
  ⟨samePlain_reflect (R := R) (S := S) (f := id) lawful (fun _ _ hx => le _ _ hx) (fun _ _ _ _ h => h) hb hc,
    samePlain_mono le⟩

/-- Two encodings of distinct plaintexts, merged by a non-injective carrier map. -/
def twoPlain : Rel Bool := fun s x => (s = [0] ∧ x = true) ∨ (s = [1] ∧ x = false)

theorem twoPlain_lawful : twoPlain.Lawful := by
  rintro x y s (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨h, rfl⟩ | ⟨h, rfl⟩) <;> simp_all

theorem no_reflect :
    twoPlain.Lawful ∧ Rel.Preserves (fun _ => ()) twoPlain (fun _ _ => True) ∧
      Rel.Lawful (fun _ _ => True : Rel Unit) ∧
      Rel.SamePlain (fun _ _ => True : Rel Unit) [0] [1] ∧ ¬ twoPlain.SamePlain [0] [1] := by
  refine ⟨twoPlain_lawful, fun _ _ _ => trivial, fun _ _ => rfl, ⟨(), trivial, trivial⟩, ?_⟩
  rintro ⟨x, (⟨_, rfl⟩ | ⟨h, _⟩), (⟨h', _⟩ | ⟨_, h''⟩)⟩ <;> simp_all

theorem per_le_of_hom {X Y : LawfulCoded.{0}} (f : X ⟶ Y) : X.code.per ≤ Y.code.per :=
  fun _ _ h => samePlain_of_preserves (f : LawfulCoded.Hom _ _).preserves h

end Silmaril.Proofs.Formats.Compression.Lossless.Per
