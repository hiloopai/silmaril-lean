module

public import Silmaril.Logic.Lem.Indreln.Source.Qualified.Standard
public import Silmaril.Logic.Lem.Standard.Thms

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Qualified.Proofs
variable {t : Surface.Target} (p : Standard.Prepared t)

private theorem ordinary {w s d pub v} (h : Adapter.Justified t w s d pub v) : pub.families = [] := by
  obtain ⟨_, _, _, _, rfl, _⟩ := h
  rfl

theorem owner {w s span ts ms rs pub v} (marked : pub.families ≠ [])
    (h : (rules p).declaration w s ⟨span, .relations ts ms rs⟩ pub v ∨
      ∃ cs, (rules p).declarationStep w s ⟨span, .relations ts ms rs⟩ pub v cs) :
    Nonempty (Evidence p w v s ⟨span, .relations ts ms rs⟩ pub) := by
  rcases h with (((main | lengths) | ours) | ⟨cs, (main | lengths) | no⟩)
  · exact (marked (ordinary (p.ownsRelations _ _ _ _ _ _ _ _ (.inl main)))).elim
  · cases lengths <;> contradiction
  · exact ours
  · exact (marked (ordinary (p.ownsRelations _ _ _ _ _ _ _ _ (.inr ⟨cs, main⟩)))).elim
  · cases lengths; contradiction
  · exact no.elim

end Silmaril.Logic.Lem.Indreln.Source.Qualified.Proofs
