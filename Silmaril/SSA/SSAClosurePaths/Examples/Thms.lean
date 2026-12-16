module

public import Silmaril.SSA.SSAClosurePaths.Examples.Defs
import Silmaril.Proofs.SSA.SSAClosurePaths.Examples

/-! # Checked infinite paths and a blocked request in the actual ordinary graph -/

public section

namespace SSA.Closure.Paths.Examples

theorem ordered_run :
    (Graph.compiled (runtime true) (spin true)).Path (Graph.entry (runtime true) (spin true) ()) ordered :=
  Proofs.ordered_run

/-- One pass around this loop attains the syntactic bound. -/
theorem period_bound : period.length = Source.budget (spin true) := rfl

theorem ordered_effects : history ordered 5 = [first true, second] := by rfl'

theorem silent_run :
    (Graph.compiled (runtime false) (spin false)).Path (Graph.entry (runtime false) (spin false) ())
      (Stream'.const none) :=
  Proofs.silent_run

/-- The same prefix reaches the second primitive with or without a reply. -/
theorem pending (e : Bool) :
    (Graph.compiled (runtime e) (spin true)).Reaches (Graph.entry (runtime e) (spin true) ())
      (beforeSecond e) (.ask ⟨true, ()⟩) :=
  Proofs.pending e

theorem blocked :
    ¬ (Graph.compiled (runtime false) (spin true)).Forever (Graph.entry (runtime false) (spin true) ()) :=
  Proofs.blocked

/-- With divergence enabled at this invocation the graph can diverge
inside the primitive. This also applies if the primitive may return. -/
theorem second_diverges (e : Bool) :
    (Graph.compiled (runtime e) (spin true)).External
      (fun log q => log = [first e] ∧ q = ⟨true, ()⟩) (Graph.entry (runtime e) (spin true) ()) :=
  ⟨_, _, pending e, rfl, rfl⟩

theorem blocked_not_divergent :
    ¬ (Graph.compiled (runtime false) (spin true)).MayDiverge (fun _ _ => False)
      (Graph.entry (runtime false) (spin true) ()) := by
  rintro (h | ⟨_, _, _, h⟩)
  · exact blocked h
  · exact h

end SSA.Closure.Paths.Examples
