module

public import Silmaril.Logic.ACL2.Translated.Admission.Defs
import Silmaril.Proofs.Logic.ACL2.Translated.Admission

@[expose] public section

namespace Silmaril.Logic.ACL2.Translated.Admission

open Standard

variable {S : Signature} (I : Interpretation S)

/-- A converted term evaluates over standard objects exactly as the checked translated term. -/
theorem toTerm_eval (add : AddLaw I) {scope : List Name} {raw : Raw} (c : Checked S scope raw)
    (env : Fin scope.length → Object) {t : Term S scope.length} (h : toTerm c = some t) :
    t.eval (objectModel S I) env = c.eval I env :=
  Proofs.Logic.ACL2.Translated.Admission.toTerm_eval I add c env t h

end Silmaril.Logic.ACL2.Translated.Admission
