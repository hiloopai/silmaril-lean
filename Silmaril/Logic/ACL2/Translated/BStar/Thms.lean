module

public import Silmaril.Logic.ACL2.Translated.BStar.Defs
import Silmaril.Proofs.Logic.ACL2.Translated.BStar

@[expose] public section

namespace Silmaril.Logic.ACL2.Translated.BStar

open Standard

variable {S : Signature} (M : Interpretation S)

/-- Evaluation preservation. In a scope without repeated names, the elaborated translated term
lowers exactly when the fragment does, and its evaluation on the named environment is the
fragment's meaning. -/
theorem elaborate_eval (binders : List Binder) (body : Raw) (scope : List Name)
    (env : Name → Object) (nodup : scope.Nodup) :
    (lower S scope (elaborate scope binders body)).map (·.eval M (named env scope)) =
      eval? M scope env binders body :=
  Proofs.Logic.ACL2.Translated.BStar.elaborate_eval M binders body scope env nodup

/-- Checked rejection. The elaborated term lowers exactly when every leaf lowers in its scope. -/
theorem elaborate_isSome (binders : List Binder) (body : Raw) {scope : List Name}
    (nodup : scope.Nodup) :
    (lower S scope (elaborate scope binders body)).isSome = wellScoped S scope binders body :=
  Proofs.Logic.ACL2.Translated.BStar.elaborate_isSome binders body nodup

/-- The fragment's meaning is defined exactly when it is well scoped, for every environment. -/
theorem eval?_isSome (binders : List Binder) (body : Raw) (scope : List Name)
    (env : Name → Object) :
    (eval? M scope env binders body).isSome = wellScoped S scope binders body :=
  Proofs.Logic.ACL2.Translated.BStar.eval?_isSome M binders body scope env

end Silmaril.Logic.ACL2.Translated.BStar
