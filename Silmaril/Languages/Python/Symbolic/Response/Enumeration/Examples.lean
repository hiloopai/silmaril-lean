module

public import Silmaril.Languages.Python.Symbolic.Response.Enumeration.Thms
public import Silmaril.Languages.Python.Symbolic.Response.Examples

/-! Concrete value-code enumeration, failed-code progress and starvation control. -/
@[expose] public section
namespace Silmaril.Languages.Python.Symbolic.Response.Enumeration.Examples
open Core.Closure.Generator Machine.Response
open Response.Examples

/-- Constructive encoding covers nonnegative integer replies in this example.
General coverage is conditional on the stated value representation, not on
arbitrary Local values being integers. -/
def present (code : Nat) : Local := .int (Int.ofNat code)

theorem earlier_code_fails : atCode present service suspended 0 = none := by decide

theorem exact_response_at_seven : atCode present service suspended 7 = some answer := by decide

theorem prefix_before_answer : answer ∉ through present service suspended 7 := by decide

theorem exact_answer_covered : answer ∈ through present service suspended 8 := by decide

/-- The real enumerator progresses past rejected values; replacing it with a
constant-code probe starves the same valid answer at every finite bound. -/
def stuck (bound : Nat) : List Candidate :=
  (List.range bound).filterMap (fun _ => atCode present service suspended 0)

theorem starvation_control (bound : Nat) : answer ∉ stuck bound := by
  simp [stuck, earlier_code_fails]

theorem undefined_write_not_enumerated : through present service badSource 12 = [] := by decide

#print axioms through_complete
#print axioms step_coverage
#print axioms exact_answer_covered
#print axioms starvation_control
end Silmaril.Languages.Python.Symbolic.Response.Enumeration.Examples
