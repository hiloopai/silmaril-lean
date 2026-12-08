module

public import Silmaril.Formats.Compression.Lossless.Institution.Family.Defs
public import Silmaril.Formats.Compression.Lossless.Institution.Thms
import Silmaril.Proofs.Formats.Compression.Lossless.Institution.Family

/-! Laws of the bridge between institution models and named families: inverse
conversions, widening preservation (not reflection), and the exact-renaming
iff through the reduct. -/

@[expose] public section

namespace Silmaril.Formats.Compression.Lossless.Inst

open CategoryTheory

variable {α : Type}

/-- A model's named family is pointwise lawful. -/
theorem Model.toNamedFamily_lawful {A : Sig} (M : Model α A) : M.toNamedFamily.Lawful :=
  fun n => (M.code n).lawful

/-- Recovering a model from its named family gives it back exactly. -/
theorem Model.ofNamedFamily_toNamedFamily {A : Sig} (M : Model α A) :
    Model.ofNamedFamily M.toNamedFamily M.toNamedFamily_lawful = M := rfl

/-- And conversely. -/
theorem Model.toNamedFamily_ofNamedFamily (F : NamedFamily α) (lawful : F.Lawful) :
    (Model.ofNamedFamily F lawful).toNamedFamily = F := rfl

/-- **Widening preserves satisfaction** forward along the induced renaming. -/
theorem sat_of_hom {F G : NamedFamily α} (hF : F.Lawful) (hG : G.Lawful) (f : NamedFamily.Hom F G)
    {φ : Sen ⟨F.Names⟩} (h : Sat (Model.ofNamedFamily F hF) φ) :
    Sat (Model.ofNamedFamily G hG) (Sen.map f.sig φ) := by
  obtain ⟨x, ht, hu⟩ := h
  exact ⟨x, f.widen _ _ _ ht, f.widen _ _ _ hu⟩

/-- Widening does not reflect satisfaction in general. -/
theorem sat_of_hom_not_reflect :
    ∃ (F G : NamedFamily Bytes) (hF : F.Lawful) (hG : G.Lawful) (f : NamedFamily.Hom F G) (φ : Sen ⟨F.Names⟩),
      Sat (Model.ofNamedFamily G hG) (Sen.map f.sig φ) ∧ ¬ Sat (Model.ofNamedFamily F hF) φ :=
  Proofs.Formats.Compression.Lossless.Institution.Family.sat_of_hom_not_reflect

/-- For an exact renaming, the source model is the reduct of the target model. -/
theorem ofNamedFamily_eq_reduct {F G : NamedFamily α} (hF : F.Lawful) (hG : G.Lawful) (f : NamedFamily.Hom F G)
    (exact : f.Exact) : Model.ofNamedFamily F hF = (Model.ofNamedFamily G hG).reduct f.sig :=
  Proofs.Formats.Compression.Lossless.Institution.Family.ofNamedFamily_eq_reduct hF hG f exact

/-- **Exact renaming**: satisfaction transfers both ways, through the institution's reduct iff. -/
theorem sat_hom_iff_of_exact {F G : NamedFamily α} (hF : F.Lawful) (hG : G.Lawful) (f : NamedFamily.Hom F G)
    (exact : f.Exact) (φ : Sen ⟨F.Names⟩) :
    Sat (Model.ofNamedFamily G hG) (Sen.map f.sig φ) ↔ Sat (Model.ofNamedFamily F hF) φ := by
  rw [sat_map_iff, ← ofNamedFamily_eq_reduct hF hG f exact]

end Silmaril.Formats.Compression.Lossless.Inst
