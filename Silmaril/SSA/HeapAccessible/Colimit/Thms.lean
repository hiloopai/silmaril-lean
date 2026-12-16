module

public import Silmaril.SSA.HeapAccessible.Colimit.Defs

/-! # Filtered colimits detected on the nominal carriers -/

@[expose] public section

namespace Silmaril.SSA.HeapAccessible

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits
variable {A H J : Type} [Nominal A H] [SmallCategory J] (F : J ⥤ Family A H)

variable [IsFiltered J] (c : Cocone F)

/-- The Set criterion for a filtered colimit works in the nominal slice too. -/
noncomputable def filteredColimit
    (hs : ∀ z : c.pt, ∃ i x, c.ι.app i x = z)
    (hi : ∀ (i : J) (x y : F.obj i), c.ι.app i x = c.ι.app i y →
      ∃ (j : J) (f : i ⟶ j), F.map f x = F.map f y) : IsColimit c :=
  let h : Function.Bijective (descend F c) :=
    ⟨((underlying F c).descColimitType_injective_iff_of_isFiltered').mpr hi,
     ((underlying F c).descColimitType_surjective_iff).mpr hs⟩
  (sliceColimit F).ofIsoColimit (Cocone.ext (bijection (descend F c) h) (fun _ => rfl))

end Silmaril.SSA.HeapAccessible
