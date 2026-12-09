module

public import Silmaril.Logic.ACL2.Translated.Mbe.Defs
import Silmaril.Proofs.Logic.ACL2.Translated.Mbe

@[expose] public section

namespace Silmaril.Logic.ACL2.Translated.Mbe

open Standard Guards

variable {S : Signature} (M : Interpretation S) (G : GuardTable S)

/-- With RETURN-LAST read logically, satisfied `:exec` obligations and `mbe` equalities make
execution succeed with the total (`:logic`) value. -/
theorem execute_sound (law : ReturnLastLaw M) {scope : List Name} {raw : Raw} (c : Checked S scope raw)
    (env : Fin scope.length → Object) (obligations : execObligation M G env c = true)
    (equalities : mbeEquality M env c = true) : execute M G env c = some (c.eval M env) :=
  Proofs.Logic.ACL2.Translated.Mbe.execute_sound M G law c env obligations equalities

/-- With verified `mbe` guards, execution of the body agrees with total evaluation wherever the
guard is non-NIL. -/
theorem execute_of_verified (law : ReturnLastLaw M) {formals : List Name} {guardRaw bodyRaw : Raw}
    {guard : Checked S formals guardRaw} {body : Checked S formals bodyRaw}
    (verified : Verified M G guard body) (env : Fin formals.length → Object)
    (holds : guard.eval M env ≠ Object.nil) : execute M G env body = some (body.eval M env) :=
  execute_sound M G law body env ((verified env).2.2 holds).1 ((verified env).2.2 holds).2

end Silmaril.Logic.ACL2.Translated.Mbe
