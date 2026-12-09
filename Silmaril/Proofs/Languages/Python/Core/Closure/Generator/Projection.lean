module

public import Silmaril.Languages.Python.Core.Closure.Generator.Defs

public section

namespace Silmaril.Proofs.Languages.Python.Core.Closure.Generator

open Silmaril.Languages.Python.Core.Closure.Generator

/-- Projection transports each individual request, not a replay of the
body. In particular the ordinary machine cannot observe an extra pull. -/
theorem run_project {H K Error : Type} (project : H → K)
    (first : H → Request → EStateM.Result Error H Reply)
    (second : K → Request → EStateM.Result Error K Reply)
    (agrees : ∀ heap request,
      projectReply project (first heap request) = second (project heap) request)
    (fuel : Nat) (frame : Frame) (heap : H) :
    (run first fuel frame heap).map id project = run second fuel frame (project heap) := by
  induction fuel generalizing frame heap with
  | zero => rfl
  | succ fuel ih =>
    unfold run
    cases decide frame with
    | error => rfl
    | ok decision =>
      cases decision with
      | complete => rfl
      | yielded => rfl
      | proceed next => exact ih next heap
      | request query next =>
        dsimp only
        rw [← agrees heap query]
        cases first heap query with
        | error => rfl
        | ok reply reached =>
          simp only [projectReply]
          cases next reply with
          | error => rfl
          | ok continuation => exact ih continuation reached

end Silmaril.Proofs.Languages.Python.Core.Closure.Generator
