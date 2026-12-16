module

public import Silmaril.SSA.ReturningRecords.Example.Defs
public import Silmaril.SSA.ReturningRecords.Thms
import Silmaril.Proofs.SSA.ReturningRecords.Example

/-! A fresh location crosses a recursive back edge. Both typings and
the equation are obtained in the original base calculus. -/

public section
namespace SSA.ReturningRecords.Example

open Ref SSA.Std HeapTypicality BaseRuleRepair Silmaril.SSA.AssertionCompleteness

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}

theorem is_heap : HeapProgram (loop (Γ := Γ)) ∧ HeapProgram (direct (Γ := Γ)) := by
  simp [HeapProgram, loop, body, direct, fragment]

theorem returning (P : Assn (model N) (Loc :: Γ)) : ReturnsOn loop (.arr Loc P .none) :=
  Proofs.returning P

theorem equation (P : Assn (model N) (Loc :: Γ)) :
    TypedEquation (specs N) (effects N) (.arr Loc .top .none)
      (realize (model N) loop) (realize (model N) direct) (.arr Loc P .none) :=
  Proofs.equation P

end SSA.ReturningRecords.Example
