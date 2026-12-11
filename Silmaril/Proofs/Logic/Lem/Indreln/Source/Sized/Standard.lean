module

public import Silmaril.Logic.Lem.Indreln.Source.Sized.Whole
public import Silmaril.Logic.Lem.Standard.Thms

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Sized.Proofs
variable {t : Surface.Target} (p : Standard.Prepared t) (L : Dialect p.types)

private theorem ordinary_publication {w s d pub v} (h : Adapter.Justified t w s d pub v) :
    pub.families = [] := by
  obtain ⟨_, _, _, _, rfl, _⟩ := h
  rfl

/-- The two relation planners publish into disjoint tables. -/
theorem owns_standard : Owns L ((policy L t).union p.rules rfl) := by
  rintro w s l ts ms rs pub v d mark ((yes | old) | ⟨cs, no | old⟩)
  · exact yes
  · exact (mark (ordinary_publication (p.ownsRelations _ _ _ _ _ _ _ _ (.inl old)))).elim
  · exact no.elim
  · exact (mark (ordinary_publication (p.ownsRelations _ _ _ _ _ _ _ _ (.inr ⟨cs, old⟩)))).elim

end Silmaril.Logic.Lem.Indreln.Source.Sized.Proofs
