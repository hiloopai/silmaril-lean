module

public import Silmaril.Logic.ACL2.Translated.RecursiveGuards.Defs
public import Silmaril.Logic.ACL2.Translated.Guards.Thms

@[expose] public section

namespace Silmaril.Logic.ACL2.Translated.RecursiveGuards

open Standard Guards

variable {S : Signature} (M : Interpretation S) (G : GuardTable S)

/-- The recursive call's guard obligation: wherever the body's obligations hold, every call of
the self symbol on the executed branches was checked against the definition's own guard. -/
theorem self_guard {formals : List Name} {guardRaw : Raw} {guard : Checked S formals guardRaw}
    {fn : S.Symbol formals.length} {total : (Fin formals.length → Object) → Object}
    (call : SelfCall M G guard fn total) (args : Fin formals.length → Object)
    (checked : G.external fn args = true) : guard.eval M args ≠ Object.nil := by
  rw [call.guarded args] at checked
  exact of_decide_eq_true checked

/-- Verified guards of a recursive definition: from arguments satisfying the guard, guarded
execution of the body succeeds with the admitted total value. The execution runs the body once; its
recursive calls are guard-checked and answered by the interpretation of the self symbol. -/
theorem guarded_agrees {formals : List Name} {guardRaw bodyRaw : Raw}
    {guard : Checked S formals guardRaw} {body : Checked S formals bodyRaw}
    {total : (Fin formals.length → Object) → Object} (verified : Verified M G guard body)
    (equation : ∀ env, body.eval M env = total env)
    (env : Fin formals.length → Object) (holds : guard.eval M env ≠ Object.nil) :
    guarded M G env body = some (total env) := by
  rw [(guarded_of_verified M G verified env).2 holds, equation]

/-- At any arguments whose self-call guard check succeeds, such as the arguments of a recursive
call the body checked, guarded execution of the body (run once, as in `guarded_agrees`) returns the
admitted value. This is not a fully recursive guarded execution. -/
theorem nested_agrees {formals : List Name} {guardRaw bodyRaw : Raw}
    {guard : Checked S formals guardRaw} {body : Checked S formals bodyRaw}
    {fn : S.Symbol formals.length} {total : (Fin formals.length → Object) → Object}
    (call : SelfCall M G guard fn total) (verified : Verified M G guard body)
    (equation : ∀ env, body.eval M env = total env)
    (args : Fin formals.length → Object) (checked : G.external fn args = true) :
    guarded M G args body = some (total args) :=
  guarded_agrees M G verified equation args (self_guard M G call args checked)

end Silmaril.Logic.ACL2.Translated.RecursiveGuards
