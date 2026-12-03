module

import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.Frames
import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.Structural

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent

open Standard Object Translated

example {S : Signature} {scope formals : List Name}
    (M : Interpretation S) (frame : Frame S scope formals)
    (body : Term S formals) (env : Fin scope.length → Object) :
    (frame.close body).eval M env = body.eval M (frame.enter M env) :=
  Frame.eval_close M frame body env

example {S : Signature} {scope : List Name}
    (M : Interpretation S) (test yes no : Term S scope)
    (env : Fin scope.length → Object) :
    (test.branch yes no).eval M env =
      if test.eval M env = .nil then no.eval M env else yes.eval M env :=
  Term.eval_branch M test yes no env

#print axioms Frame.eval_close
#print axioms Term.eval_branch

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent
