module

public import Silmaril.Languages.Python.Core.Closure.Call.IntegerKeywords.Defs
import Silmaril.Proofs.Languages.Python.Core.Closure.Call.IntegerKeywords

public section
namespace Silmaril.Languages.Python.Core.Closure.Call.IntegerKeywords

/-- Accepted inputs give exactly one value per declared slot, in order,
using the explicit input when present and the saved omission value otherwise. -/
theorem prepare_sound {names : List String} {defaults : List Int} {actuals : Actuals} {values : List Int}
    (bound : prepare? names defaults actuals = some values) :
    actuals.valid names defaults = true ∧ values.length = names.length ∧
    List.Forall₂ (fun slot value => slotValue (actuals.supplied names) slot = some value)
      (slots names defaults) values := Proofs.Languages.Python.Core.Closure.Call.IntegerKeywords.prepare_sound bound

end Silmaril.Languages.Python.Core.Closure.Call.IntegerKeywords
