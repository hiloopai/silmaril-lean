module

public import Silmaril.SSA.SSAClosurePaths.Examples.Defs
import Silmaril.Proofs.SSA.SSAClosurePaths.Examples

/-! # Checked infinite paths and a blocked request in the actual ordinary graph -/

public section

namespace SSA.Closure.Paths.Examples

theorem ordered_run :
    (Registers.machine (runtime true) (spin true).ordinary).Path (Registers.start (runtime true) _ ()) ordered :=
  Proofs.ordered_run

/-- One pass around this loop attains the syntactic bound. -/
theorem period_bound : period.length = Source.budget (spin true) := rfl

theorem ordered_effects : history ordered 5 = [first true, second] := by rfl'

theorem silent_run :
    (Registers.machine (runtime false) (spin false).ordinary).Path (Registers.start (runtime false) _ ())
      (Stream'.const none) :=
  Proofs.silent_run

/-- The same prefix reaches the second primitive with or without a reply. -/
theorem pending (e : Bool) :
    (Registers.machine (runtime e) (spin true).ordinary).Reaches (Registers.start (runtime e) _ ())
      (beforeSecond e) (.ask ⟨true, ()⟩) :=
  Proofs.pending e

theorem blocked :
    ¬ (Registers.machine (runtime false) (spin true).ordinary).Forever (Registers.start (runtime false) _ ()) :=
  Proofs.blocked

/-- With divergence enabled at this invocation the graph can diverge
inside the primitive. This also applies if the primitive may return. -/
theorem second_diverges (e : Bool) :
    (Registers.machine (runtime e) (spin true).ordinary).External
      (fun log q => log = [first e] ∧ q = ⟨true, ()⟩) (Registers.start (runtime e) _ ()) :=
  ⟨_, _, pending e, rfl, rfl⟩

theorem blocked_not_divergent :
    ¬ (Registers.machine (runtime false) (spin true).ordinary).MayDiverge (fun _ _ => False)
      (Registers.start (runtime false) _ ()) := by
  rintro (h | ⟨_, _, _, h⟩)
  · exact blocked h
  · exact h

end SSA.Closure.Paths.Examples
