module

public import Silmaril.Logic.ACL2.Translated.StobjFlow.MvLet.Defs
public import Silmaril.Logic.ACL2.Translated.Guards.Defs
import Silmaril.Logic.ACL2.Translated.Guards.Thms
import Silmaril.Proofs.Logic.ACL2.Translated.StobjFlowMvLet

@[expose] public section

namespace Silmaril.Logic.ACL2.Translated.StobjFlow

open Standard Guards

variable {S : Signature} (M : Interpretation S) (G : GuardTable S) (T : FlowTable S) (MT : MvTable S)
  (stobjs : List Name) (recognizer : Name → Object → Bool) (mvNth : Name)

/-- A checked caller, run by guarded execution from recognized stobjs, returns a recognized stobj
of its kind whenever execution succeeds. -/
theorem caller_recognized (law : TableLaw M G T recognizer) (mvLaw : MvTableLaw M G T MT recognizer)
    (nth : NthLaw M mvNth) {scope : List Name} {raw : Raw} {c : Checked S scope raw}
    {env : Fin scope.length → Object} {kind : Option Name} {value : Object}
    (flows : flowCaller stobjs T MT mvNth c = some kind) (recognized : Recognized stobjs recognizer env)
    (runs : guarded M G env c = some value) : ∀ s, kind = some s → recognizer s value = true :=
  Proofs.Logic.ACL2.Translated.StobjFlow.flowCaller_sound M G T MT stobjs recognizer mvNth law mvLaw nth
    c env kind value flows recognized runs

/-- The caller's state-return contract: with satisfied guard obligations, guarded execution
succeeds with the total logical value, which is a recognized stobj of the caller's kind. -/
theorem caller_contract (law : TableLaw M G T recognizer) (mvLaw : MvTableLaw M G T MT recognizer)
    (nth : NthLaw M mvNth) {scope : List Name} {raw : Raw} {c : Checked S scope raw}
    {env : Fin scope.length → Object} {kind : Option Name}
    (flows : flowCaller stobjs T MT mvNth c = some kind) (recognized : Recognized stobjs recognizer env)
    (obligations : obligation M G env c = true) :
    guarded M G env c = some (c.eval M env) ∧ ∀ s, kind = some s → recognizer s (c.eval M env) = true :=
  have runs := guarded_of_obligation M G c env obligations
  ⟨runs, caller_recognized M G T MT stobjs recognizer mvNth law mvLaw nth flows recognized runs⟩

end Silmaril.Logic.ACL2.Translated.StobjFlow
