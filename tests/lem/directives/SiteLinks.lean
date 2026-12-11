module

public import Compared
public import Silmaril.Logic.Lem.Directives.Readback.Provenance.Batch
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Directives.Readback.Provenance.Maybe
import all Init.Data.String.Modify

/-! Check the original sites independently of the exported propositions. -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Paired
open Shallow NativeFields
variable {ss : Elaboration.Sources}
set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000

def checkSites (d : Standard.Linked target ss) :=
  (Options.inputs? d).any (fun L => (Directives.Readback.Provenance.Maybe.links? d L).isSome)

theorem sitesChecked (parsed : Elaboration.parseSources ss = .ok AST.inputs) :
    test parsed checkSites = some true := by lem_rfl

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Paired
