module

public import Silmaril.Logic.Lem.Elaboration.Layout.Trace
import Silmaril.Proofs.Logic.Lem.Elaboration.Signatures

/-! # Locate an excluded declaration inside the exact selected traversal -/

public section
namespace Silmaril.Logic.Lem.Elaboration.Proofs

theorem locateRecorded {t s ds u jobs sites d path} (trace : Trace t s ds u jobs sites)
    (off : recorded t d = true) (src : Occurs d s.path ds path) :
    ∃ scope span, scope.path = path ∧ (scope, ⟨span, d⟩) ∈ sites := by
  induction trace with
  | done => cases src
  | step hd _ ih =>
    cases src with
    | head => exact ⟨_, _, rfl, by simp only [recordSite, off]; exact .head _⟩
    | tail h =>
      obtain ⟨q, l, e, mem⟩ := ih ((path_step hd).symm ▸ h)
      refine ⟨q, l, e, ?_⟩
      unfold recordSite
      split <;> first | exact mem | exact .tail _ mem
    | nest =>
      cases hd with
      | inactive h => cases h
      | install _ _ h => cases h
  | nest _ _ ib ir =>
    cases src with
    | head => cases off
    | tail h =>
      obtain ⟨q, l, e, mem⟩ := ir h
      exact ⟨q, l, e, List.mem_append_right _ mem⟩
    | nest h =>
      obtain ⟨q, l, e, mem⟩ := ib h
      exact ⟨q, l, e, List.mem_append_left _ mem⟩

end Silmaril.Logic.Lem.Elaboration.Proofs
