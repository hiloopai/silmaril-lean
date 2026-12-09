module

public import Silmaril.Formats.Dasl.Json.Defs

public section

namespace Silmaril.Proofs.Formats.Dasl.Json

open Silmaril.Formats Silmaril.Formats.Dasl.Json

theorem lowerNumber_lexeme (token : String) (number : JsonWire.Decimal) :
    numberLexeme? (lowerNumber token number) = some token.toUTF8 := by
  unfold lowerNumber
  split
  · rfl
  · dsimp only
    split
    · rename_i spelling
      rw [numberLexeme?, spelling, String.ofList_toList]
    · rfl

end Silmaril.Proofs.Formats.Dasl.Json
