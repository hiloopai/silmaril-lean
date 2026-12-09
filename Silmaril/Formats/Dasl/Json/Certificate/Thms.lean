module

public import Silmaril.Formats.Dasl.Json.Thms

public section

namespace Silmaril.Formats.Dasl.Json

theorem lookup_found {root child : Value} {step : JsonStep} {rest : JsonPath} {result : Option Value}
    (edge : step? root step = some child) (tail : lookup child rest = result) :
    lookup root (step :: rest) = result := by
  rw [lookup_cons, edge]
  exact tail

theorem lookup_missing {root : Value} {step : JsonStep} (rest : JsonPath)
    (edge : step? root step = none) : lookup root (step :: rest) = none := by
  rw [lookup_cons, edge]
  rfl

/-- Transport a routed step through a named value without reducing `step?`. -/
theorem step_via {root decoded : Value} {step : JsonStep} {selected result : Option Value}
    (same : root = decoded) (routed : step? decoded step = selected) (checked : selected = result) :
    step? root step = result := same ▸ routed.trans checked

/-- Move a private route proof to the public snapshot name. -/
theorem lookup_via {root decoded : Value} {path : JsonPath} {result : Option Value}
    (same : root = decoded) (checked : lookup decoded path = result) : lookup root path = result :=
  same ▸ checked

end Silmaril.Formats.Dasl.Json
