module

public import Silmaril.Logic.ACL2.X86Run.WithStep.CompatibilityBounds.Check
public import Silmaril.Logic.ACL2.X86Run.WithStep.AddressModeDispatch.Check
import Silmaril.Logic.ACL2.X86Run.WithStep.AddressModeDispatch.Thms
import Silmaril.Logic.ACL2.X86Run.WithStep.LongModeCandidate.Thms
import Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.CompatibilityBounds

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.CompatibilityBounds

open Standard Object

theorem segmentBase_equation (index state : Object) :
    segmentBase index state = eval Source.segmentBaseFormals Source.segmentBase (by decide)
      ![index, state] := rfl

theorem segmentBaseA_equation (index state : Object) :
    segmentBase index state = eval Source.segmentBaseAFormals Source.segmentBaseA (by decide)
      ![index, state] := rfl

theorem descriptorDB_equation (attributes : Object) :
    descriptorDB attributes = eval Source.descriptorDBFormals Source.descriptorDB (by decide)
      (fun _ => attributes) := rfl

theorem descriptorE_equation (attributes : Object) :
    descriptorE attributes = eval Source.descriptorEFormals Source.descriptorE (by decide)
      (fun _ => attributes) := rfl

theorem descriptorFix_equation (attributes : Object) :
    loghead (integer 16) attributes = eval Source.descriptorFixFormals Source.descriptorFix
      (by decide) (fun _ => attributes) := rfl

theorem bounds_equation (mode segment state : Object) :
    bounds mode segment state = eval Source.boundsFormals Source.bounds (by decide)
      ![mode, segment, state] :=
  Proofs.Logic.ACL2.X86Run.WithStep.CompatibilityBounds.bounds_equation mode segment state

/-- The mode-one continuation consumes the checked bounds result at the original call site. -/
theorem continue_equation (address segment size state : Object) :
    continueAtCompatibility address segment size state =
      eval Source.continuationFormals Source.continuation (by decide)
        ![integer 1, address, segment, size, state] :=
  Proofs.Logic.ACL2.X86Run.WithStep.CompatibilityBounds.continue_equation address segment size state

/-- The checked source dispatch consumes the checked mode-one continuation and the
mode-zero candidate. The canonical-result lambda is the explicit supplied function. -/
theorem addressWithFinalizer_equation (finalize : Object → Object)
    (mode address segment size state : Object) :
    addressWithFinalizer finalize mode address segment size state =
      AddressModeDispatch.eval AddressModeDispatch.Source.dispatchFormals AddressModeDispatch.Source.dispatch
        (by decide) ![mode, segment, state,
          finalize (LongModeCandidate.eval LongModeCandidate.Source.candidateFormals
            LongModeCandidate.Source.candidate (by decide) ![address, segment,
              LongModeCandidate.eval LongModeCandidate.Source.boundsFormals LongModeCandidate.Source.bounds
                (by decide) ![segment, state]]),
          eval Source.continuationFormals Source.continuation (by decide)
            ![integer 1, address, segment, size, state]] := by
  rw [← LongModeCandidate.candidate_equation, ← continue_equation]
  exact AddressModeDispatch.dispatch_equation mode segment state _ _

end Silmaril.Logic.ACL2.X86Run.WithStep.CompatibilityBounds
