module

public import Silmaril.Logic.ACL2.X86Run.WithStep.LongModeCandidate.Check
import Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.LongModeCandidate

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.LongModeCandidate

open Standard Object Status

theorem unsigned64_equation (value : Object) :
    Timestamp.narrow value =
      eval Source.unsigned64Formals Source.unsigned64 (by decide) (fun _ => value) := rfl

theorem signed64_equation (value : Object) :
    signed64 value = eval Source.signed64Formals Source.signed64 (by decide) (fun _ => value) := rfl

theorem hide_equation (value : Object) :
    value = eval Source.hideFormals Source.hide (by decide) (fun _ => value) := rfl

theorem boundsAt64_equation (segment state : Object) :
    boundsAt64 segment state = eval Source.boundsFormals Source.bounds (by decide) ![segment, state] :=
  Proofs.Logic.ACL2.X86Run.WithStep.LongModeCandidate.boundsAt64_equation segment state

theorem candidateFromBounds_equation (effective segment bounds : Object) :
    candidateFromBounds effective segment bounds =
      eval Source.candidateFormals Source.candidate (by decide) ![effective, segment, bounds] :=
  Proofs.Logic.ACL2.X86Run.WithStep.LongModeCandidate.candidateFromBounds_equation effective segment bounds

/-- Substitute the checked mode-zero bounds result for the supplied call at its source position. -/
theorem candidate_equation (effective segment state : Object) :
    candidate effective segment state = eval Source.candidateFormals Source.candidate (by decide)
      ![effective, segment, eval Source.boundsFormals Source.bounds (by decide) ![segment, state]] := by
  simp only [candidate, ← boundsAt64_equation, candidateFromBounds_equation]

end Silmaril.Logic.ACL2.X86Run.WithStep.LongModeCandidate
