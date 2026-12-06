module

public import Silmaril.Languages.Starlark.Functions.Builtins.Ordinal.Defs
public import Silmaril.Languages.Starlark.Functions.Arguments.Defs

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists Lists.Iteration

namespace Ordinal

inductive Counts : RuneCursor → Nat → Prop where
  | endOfText {cursor} : RuneSteps cursor none → Counts cursor 0
  | next {cursor rune rest count} : RuneSteps cursor (some (rune, rest)) → Counts rest count →
      Counts cursor (count + 1)

/-- Exactly one reached rune is accepted; a multiple-rune error records
all decoded units without confusing byte width with the rune count. -/
inductive ReadsText (cursor : RuneCursor) : Except Error Nat → Prop where
  | empty : RuneSteps cursor none → ReadsText cursor (.error (.ordTextLength 0))
  | single {rune rest} : RuneSteps cursor (some (rune, rest)) → RuneSteps rest none →
      ReadsText cursor (.ok rune.toNat)
  | multiple {first rest second tail suffix} : RuneSteps cursor (some (first, rest)) →
      RuneSteps rest (some (second, tail)) → Counts tail suffix →
      ReadsText cursor (.error (.ordTextLength (suffix + 2)))

inductive ReadsBinary (payload : Array UInt8) : Except Error Nat → Prop where
  | single {byte} : payload.toList = [byte] → ReadsBinary payload (.ok byte.toNat)
  | length : payload.toList.length ≠ 1 → ReadsBinary payload (.error (.ordBytesLength payload.toList.length))

end Ordinal

/-- This boundary sees the argument only after ordinary delivery, arity and
keyword checks. It never changes the reached state. -/
inductive Ordinals (state : State) (value : Lists.Value) : Outcome Lists.Value → Prop where
  | wrongType : value.stringBytes? = none → value.bytes? = none →
      Ordinals state value (.error (.builtinType .ord value) state)
  | text {bytes result} : value.stringBytes? = some bytes → Ordinal.ReadsText ⟨⟨bytes⟩, 0⟩ result →
      Ordinals state value (fromExcept (result.map fun n => .scalar (.int n)) state)
  | binary {payload result} : value.stringBytes? = none → value.bytes? = some payload →
      Ordinal.ReadsBinary payload result →
      Ordinals state value (fromExcept (result.map fun n => .scalar (.int n)) state)

/-- Stock argument validation rejects any keyword before positional arity.
The actuals here have already been evaluated and expanded. -/
inductive OrdCalls (state : State) : Actual → Outcome Lists.Value → Prop where
  | keyword {values name value rest} :
      OrdCalls state ⟨values, (name, value) :: rest⟩ (.error (.builtinKeyword .ord name) state)
  | arity {values : List Lists.Value} : values.length ≠ 1 →
      OrdCalls state ⟨values, []⟩ (.error (.builtinArity .ord 1 1 values.length) state)
  | ordinal {value out} : Ordinals state value out → OrdCalls state ⟨[value], []⟩ out

end Silmaril.Languages.Starlark.Functions.Builtins
