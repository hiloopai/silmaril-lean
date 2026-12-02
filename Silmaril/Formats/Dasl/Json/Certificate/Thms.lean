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

end Silmaril.Formats.Dasl.Json
