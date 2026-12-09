module

public import Silmaril.Logic.ACL2.Translated.Guards.Defs
import Silmaril.Proofs.Logic.ACL2.Translated.Guards

@[expose] public section

namespace Silmaril.Logic.ACL2.Translated.Guards

open Standard

variable {S : Signature} (M : Interpretation S) (G : GuardTable S)

/-- Satisfied obligations make guarded execution succeed with the total value. -/
theorem guarded_of_obligation {scope : List Name} {raw : Raw} (c : Checked S scope raw)
    (env : Fin scope.length → Object) (h : obligation M G env c = true) :
    guarded M G env c = some (c.eval M env) :=
  Proofs.Logic.ACL2.Translated.Guards.guarded_of_obligation M G c env h

/-- With verified guards, guarded execution of the guard and, where the guard is non-NIL, of the
body succeed and agree with total evaluation. -/
theorem guarded_of_verified {formals : List Name} {guardRaw bodyRaw : Raw}
    {guard : Checked S formals guardRaw} {body : Checked S formals bodyRaw}
    (verified : Verified M G guard body) (env : Fin formals.length → Object) :
    guarded M G env guard = some (guard.eval M env) ∧
      (guard.eval M env ≠ Object.nil → guarded M G env body = some (body.eval M env)) :=
  ⟨guarded_of_obligation M G guard env (verified env).1,
    fun h => guarded_of_obligation M G body env ((verified env).2 h)⟩

end Silmaril.Logic.ACL2.Translated.Guards
