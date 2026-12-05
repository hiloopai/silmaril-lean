module

public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.Frames
public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.OuterSource

@[expose] public section

/-!
The pinned PML4 parent's outer lambda and its APP-VIEW split.

`OuterSource.body` is the complete pinned parent body: the existing outer frame around the IF
on `(NOT (APP-VIEW X86))`, whose walking arm is the generated frames around the generated
remainder and whose other arm returns `(T 0 X86)`. `split` closes the outer frame and the IF
around any walking-arm term. `split_eval` evaluates it as #7398's `Pml4Walk.prelude` given
the walking arm's evaluation as a hypothesis; that arm is not evaluated here.
-/

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.Outer

open Standard Object Translated

/-- The quoted `__FUNCTION__` actual of the outer frame. -/
def functionName : Object :=
  .symbol ((Symbol.ofName? ⟨"X86ISA", "IA32E-LA-TO-PA-PML4-TABLE"⟩).get (by decide))

variable (calls : Pml4Walk.Calls)

def test : Term (signature calls) Source.linearScope := Term.ofRaw _ _ OuterSource.appViewTest (by rfl)

def appViewReturn : Term (signature calls) Source.linearScope :=
  Term.ofRaw _ _ OuterSource.appViewReturn (by rfl)

/-- The pinned walking arm, lowered as a whole. -/
def walking : Term (signature calls) Source.linearScope := Term.ofRaw _ _ OuterSource.walking (by rfl)

/-- The outer frame and APP-VIEW IF around a walking-arm term. -/
def split (arm : Term (signature calls) Source.linearScope) : Term (signature calls) Source.outerScope :=
  (outer calls).close ((test calls).branch arm (appViewReturn calls))

/-- The complete pinned parent body, lowered in the parent signature. -/
def body : Term (signature calls) Source.outerScope := split calls (walking calls)

theorem split_source (arm : Term (signature calls) Source.linearScope) :
    (split calls arm).raw =
      .lambda Source.outerFormals (.ite OuterSource.appViewTest arm.raw OuterSource.appViewReturn)
        Source.outerActuals := rfl

/-- Exact raw equality with the complete pinned parent body. -/
theorem body_source : (body calls).raw = OuterSource.body := rfl

/-! The parent's formals, `Source.outerScope`, are LIN-ADDR, BASE-ADDR, then #7398's `ctrl`
order WP, SMEP, SMAP, AC, NXE, IMPLICIT-SUPERVISOR-ACCESS, R-W-X, CPL, then X86. -/

/-- The outer frame binds `__FUNCTION__` and reorders the parent's formals. -/
theorem outer_enter (linear base state : Object) (ctrl : Pml4EntryFields.Control) :
    (outer calls).enter (interpretation calls)
        ![linear, base, ctrl 0, ctrl 1, ctrl 2, ctrl 3, ctrl 4, ctrl 5, ctrl 6, ctrl 7, state] =
      ![functionName, base, ctrl 7, ctrl 6, ctrl 5, ctrl 4, ctrl 3, ctrl 2, ctrl 1, ctrl 0, linear, state] := by
  rfl

/-- The IF evaluates its test to `(NOT (APP-VIEW X86))`. -/
theorem test_eval (env : Fin 12 → Object) :
    (test calls).eval (interpretation calls) env = (Status.appView (env 11)).logicalNot := rfl

/-- The other arm returns `(T 0 X86)`. -/
theorem appViewReturn_eval (env : Fin 12 → Object) :
    (appViewReturn calls).eval (interpretation calls) env = .ofList [truth, integer 0, env 11] := rfl

/-- The outer frame and APP-VIEW IF evaluate as #7398's prelude, given the walking arm's
evaluation on the branch where `(NOT (APP-VIEW X86))` is non-NIL. -/
theorem split_eval (arm : Term (signature calls) Source.linearScope) (resume : Pml4EntryFields.Call 4)
    (linear base state : Object) (ctrl : Pml4EntryFields.Control)
    (walk : (Status.appView state).logicalNot ≠ nil →
      arm.eval (interpretation calls)
          ![functionName, base, ctrl 7, ctrl 6, ctrl 5, ctrl 4, ctrl 3, ctrl 2, ctrl 1, ctrl 0, linear, state] =
        Pml4Walk.prelude calls resume linear base state) :
    (split calls arm).eval (interpretation calls)
        ![linear, base, ctrl 0, ctrl 1, ctrl 2, ctrl 3, ctrl 4, ctrl 5, ctrl 6, ctrl 7, state] =
      Pml4Walk.prelude calls resume linear base state := by
  have frame : (split calls arm).eval (interpretation calls)
        ![linear, base, ctrl 0, ctrl 1, ctrl 2, ctrl 3, ctrl 4, ctrl 5, ctrl 6, ctrl 7, state] =
      ((test calls).branch arm (appViewReturn calls)).eval (interpretation calls)
        ((outer calls).enter (interpretation calls)
          ![linear, base, ctrl 0, ctrl 1, ctrl 2, ctrl 3, ctrl 4, ctrl 5, ctrl 6, ctrl 7, state]) := rfl
  rw [frame]
  erw [outer_enter, Term.eval_branch, test_eval, appViewReturn_eval]
  change (if (Status.appView state).logicalNot = nil then Object.ofList [truth, integer 0, state]
    else arm.eval (interpretation calls)
      ![functionName, base, ctrl 7, ctrl 6, ctrl 5, ctrl 4, ctrl 3, ctrl 2, ctrl 1, ctrl 0, linear, state]) = _
  by_cases view : (Status.appView state).logicalNot = nil
  · rw [ite_eq_left view, Pml4Walk.prelude, ite_eq_left view]
  · rw [ite_eq_right view, walk view]

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.Outer
