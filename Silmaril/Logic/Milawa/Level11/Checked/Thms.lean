module

public import Silmaril.Logic.Milawa.Level11.Checked.Defs
import Silmaril.Proofs.Logic.Milawa.Level11.Checked

public section

namespace Silmaril.Milawa.Level11

theorem termSyntax_of_arity {ctx : Context} {scope : String → Bool} {term : Term}
    (wf : term.wellFormed ctx.hasArity scope = true) :
    term.wellFormed (fun _ _ => true) scope = true :=
  Proofs.termSyntax_of_arity wf

theorem formulaSyntax_of_arity {ctx : Context} {f : Formula}
    (wf : f.wellFormed ctx.hasArity = true) : f.syntaxOk = true :=
  Proofs.formulaSyntax_of_arity wf

end Silmaril.Milawa.Level11
