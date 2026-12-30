module

public import Silmaril.ProofFormats.TLA.Integer.NamedHave.Plain.Absent
public import Silmaril.ProofFormats.TLA.Integer.NamedHave.Plain.Evidence

/-! The mixed `HAVE` and named `SUFFICES` examples reuse the same countervaluation.
Neither the transfer nor the countervaluation needs the exact `HAVE` fixtures. -/

namespace Silmaril.ProofFormats.TLA.Integer.MixedHave.Examples

open Silmaril.Logic.Temporal.TLA
open Smt.Integer Smt.Integer.Leaf DataElab.Tagged
open Integer.NamedHave.Plain.Examples (absentContinuation)

universe u

/-- Same obligations, so the same admission: a refutation of one leaf refutes the other. -/
public theorem admit_of_obligation {a b : Scoped} (same : a.obligation = b.obligation) :
    a.admit = b.admit := by
  simp only [Scoped.admit, same]

/-- A leaf with the `absent` obligation of `NamedHave.Plain.Examples` is invalid in every
policy: `d = 1, x = y = 0, flag = FALSE`. -/
public theorem invalid_of_absent {leaf : Scoped}
    (same : leaf.obligation = absentContinuation.obligation) (policy : Policy.{u}) :
    ¬ leaf.Valid policy :=
  Scoped.not_valid_of_assignment
    ((admit_of_obligation same).trans NamedHave.Plain.Examples.absent_admit)
    NamedHave.Plain.Examples.counter_sorted
    fun φ member => List.all_eq_true.mp NamedHave.Plain.Examples.counter_sat φ member

end Silmaril.ProofFormats.TLA.Integer.MixedHave.Examples
