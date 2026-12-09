module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringCharacter.Scan.Defs
public import Silmaril.Languages.Starlark.Lists.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists (Outcome State)

/-- An exhausted scan accepts. The first rejected scalar ends the scan. -/
inductive ScalarScans (accepts : Char → Prop) : List Char → Bool → Prop where
  | done : ScalarScans accepts [] true
  | rejected {c : Char} {rest : List Char} : ¬ accepts c → ScalarScans accepts (c :: rest) false
  | accepted {c : Char} {rest : List Char} {flag : Bool} :
      accepts c → ScalarScans accepts rest flag → ScalarScans accepts (c :: rest) flag

/-- The empty receiver is false. Success preserves every part of the dispatch store. -/
inductive StringScalarTests (accepts : Char → Prop) (state : State) (text : String) :
    Outcome Lists.Value → Prop where
  | empty : text = "" → StringScalarTests accepts state text (.ok (.scalar (.bool false)) state)
  | scanned {flag : Bool} : text ≠ "" → ScalarScans accepts text.toList flag →
      StringScalarTests accepts state text (.ok (.scalar (.bool flag)) state)

end Silmaril.Languages.Starlark.Functions.Builtins
