module

public import Silmaril.Formats.Dasl.Json.Defs
import Silmaril.Proofs.Formats.Dasl.Json.Profile

public section

namespace Silmaril.Formats.Dasl.Json

theorem lowerNumber_lexeme (token : String) (number : JsonWire.Decimal) :
    numberLexeme? (lowerNumber token number) = some token.toUTF8 :=
  Proofs.Formats.Dasl.Json.lowerNumber_lexeme token number

/-- The empty path and one-step composition laws hold for every DASL value. -/
theorem lookup_nil (value : Value) : lookup value [] = some value := rfl

theorem lookup_cons (value : Value) (step : JsonStep) (path : JsonPath) :
    lookup value (step :: path) = (step? value step).bind (lookup · path) := rfl

end Silmaril.Formats.Dasl.Json
