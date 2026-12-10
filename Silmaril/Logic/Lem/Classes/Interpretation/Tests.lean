module

import Silmaril.Logic.Lem.Classes.Interpretation.Thms
meta import Silmaril.Logic.Lem.Classes.Interpretation.Defs

namespace Silmaril.Logic.Lem.Classes
open Core

local instance : TypeModel := TypeModel.unit

private def flag : Class := ⟨["Flag"], [("flag", .arr (.param 0) .bool)], false⟩
private def req : Requirement 1 := ⟨flag, 0⟩
private def δ : TyEnv 1 := fun _ => ⟨Bool, false⟩

/-- Interpret the same abstract method twice with different dictionaries. -/
private def run (f : Bool → Bool) (x : Bool) : Option Bool := do
  let ds : Values TypeModel.unit δ := fun p =>
    if h : req = p then some (h ▸ ((f, true) : Val δ req.goal.dict)) else none
  let d ← (Evidence.need req).interpret Data.model δ ds
  return Dictionary.get (ts := flag.field (.param 0)) δ d (0 : Fin 1) x

#guard run id true == some true
#guard run Bool.not true == some false
#guard ((Evidence.need req).interpret Data.model δ (fun _ => none)).isNone

end Silmaril.Logic.Lem.Classes
