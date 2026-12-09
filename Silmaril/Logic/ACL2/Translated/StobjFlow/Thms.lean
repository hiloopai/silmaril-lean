module

public import Silmaril.Logic.ACL2.Translated.StobjFlow.Defs
import Silmaril.Logic.ACL2.Translated.Guards.Thms
import Silmaril.Proofs.Logic.ACL2.Translated.StobjFlow

@[expose] public section

namespace Silmaril.Logic.ACL2.Translated.StobjFlow

open Standard Guards

variable {S : Signature} (M : Interpretation S) (G : GuardTable S) (T : FlowTable S)
  (stobjs : List Name) (recognizer : Name → Object → Bool)

/-- A flow-checked term of stobj kind `s`, run by guarded execution from recognized stobjs, returns
a recognized `s` whenever execution succeeds. -/
theorem guarded_recognized (law : TableLaw M G T recognizer) {scope : List Name} {raw : Raw}
    {c : Checked S scope raw} {env : Fin scope.length → Object} {s : Name} {value : Object}
    (flows : flow stobjs T c = some (some s)) (recognized : Recognized stobjs recognizer env)
    (runs : guarded M G env c = some value) : recognizer s value = true :=
  Proofs.Logic.ACL2.Translated.StobjFlow.flow_sound M G T stobjs recognizer law c env _ value flows
    recognized runs s rfl

/-- The state-return contract: with satisfied guard obligations, guarded execution succeeds with
the total logical value, and that value is a recognized stobj. -/
theorem contract (law : TableLaw M G T recognizer) {scope : List Name} {raw : Raw}
    {c : Checked S scope raw} {env : Fin scope.length → Object} {s : Name}
    (flows : flow stobjs T c = some (some s)) (recognized : Recognized stobjs recognizer env)
    (obligations : obligation M G env c = true) :
    guarded M G env c = some (c.eval M env) ∧ recognizer s (c.eval M env) = true :=
  have runs := guarded_of_obligation M G c env obligations
  ⟨runs, guarded_recognized M G T stobjs recognizer law flows recognized runs⟩

end Silmaril.Logic.ACL2.Translated.StobjFlow
