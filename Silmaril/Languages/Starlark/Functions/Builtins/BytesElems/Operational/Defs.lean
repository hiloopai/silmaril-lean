module

public import Silmaril.Languages.Starlark.Functions.Arguments.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.BytesElems.Defs

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.BytesElems

open Lists

/-- The wrapper protocol consumes zero delivered positional and keyword
arguments. Validation, after evaluation and spread delivery, precedes creation. -/
inductive Calls (payload : Array UInt8) (state : State) : Actual → Outcome Lists.Value → Prop where
  | view : Calls payload state ⟨[], []⟩ (.ok (.bytesElems payload) state)
  | keyword {positionals name value rest} :
      Calls payload state ⟨positionals, (name, value) :: rest⟩ (.error (.builtinKeyword (.bytesElems payload) name) state)
  | arity {positionals : List Lists.Value} : positionals ≠ [] →
      Calls payload state ⟨positionals, []⟩ (.error (.builtinArity (.bytesElems payload) 0 0 positionals.length) state)

/-- Only `list` consumes this materialization rule. The rows denote exact
unsigned Starlark integers, independent of the ordinal cursor implementation. -/
inductive Collects (payload : Array UInt8) : Except Error (List Lists.Value) → Prop where
  | rows : payload.size ≤ sequenceSizeLimit →
      Collects payload (.ok (payload.toList.map fun octet => .scalar (.int octet.toNat)))
  | limit : sequenceSizeLimit < payload.size → Collects payload (.error (.sequenceSizeLimit payload.size))

/-- Both public string conversions observe the same checked wrapper display. -/
inductive Displays (payload : Array UInt8) : Except Error Lists.Value → Prop where
  | rendered : 1 + quoteStringSize ⟨payload⟩ + suffix.length ≤ sequenceSizeLimit →
      Displays payload (.ok (Value.ofStringBytes (98 :: (quoteStringBytes ⟨payload⟩ ++ suffix)).toArray))
  | limit : sequenceSizeLimit < 1 + quoteStringSize ⟨payload⟩ + suffix.length →
      Displays payload (.error (.sequenceSizeLimit (1 + quoteStringSize ⟨payload⟩ + suffix.length)))

end Silmaril.Languages.Starlark.Functions.Builtins.BytesElems
