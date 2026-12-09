module

public import Silmaril.Languages.Starlark.IntegerText.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.IntegerText

public section

namespace Silmaril.Languages.Starlark.IntegerText

/-- Horner accumulation agrees with positional weights at every suffix. -/
theorem scanDigits_iff (base : Nat) (chars : List Char) (acc result : Nat) :
    scanDigits base chars acc = some result ↔
      ∃ n, DigitsValue base chars n ∧ result = n + acc * base ^ chars.length :=
  Proofs.Languages.Starlark.IntegerText.scanDigits_iff base chars acc result

theorem readsInteger_iff (base : Nat) (chars : List Char) (value : Int) :
    ReadsInteger base chars value ↔ parse base chars = some value :=
  Proofs.Languages.Starlark.IntegerText.readsInteger_iff base chars value

end Silmaril.Languages.Starlark.IntegerText
