module

public import Silmaril.Languages.Python.Core.Closure.Call.Defs

/-! # Bind supplied positionals and saved trailing defaults

Default expressions have already been evaluated and their values belong to
the selected function. This interface consumes those values with the
function's declaration-ordered parameter destinations.
-/

@[expose] public section

namespace Silmaril.Languages.Python.Core.Closure.Call

/-- One saved value for each trailing optional parameter, in declaration order. -/
structure PositionalDefaults {layout : Layout} (parameters : Parameters layout) where
  values : List Value
  fits : values.length ≤ parameters.slots.length

namespace PositionalDefaults

variable {layout : Layout} {parameters : Parameters layout}

/-- Existing layout budget for the checked module integer-suffix profile. -/
def integerSuffixParameterLimit : Nat := 8

/-- Profile shared by source lowering and checked module publication. The
trailing suffix is already bounded by `fits`; the only size budget is the
existing bound on the entire positional layout. -/
def integerSuffixProfile (defaults : PositionalDefaults parameters) : Bool :=
  decide (parameters.slots.length ≤ integerSuffixParameterLimit) && !defaults.values.isEmpty &&
    defaults.values.all (fun | .int _ => true | _ => false)

/-- The fixed destinations are exactly the prefix before the collector. -/
def fixedPrefix (parameters : Parameters layout) : Parameters layout :=
  ⟨parameters.slots.dropLast, (List.dropLast_sublist _).nodup parameters.distinct⟩

/-- Recheck the linked suffix against the fixed prefix rather than the full
layout; the last local slot is reserved for the collector. -/
def collectorFixed? (defaults : PositionalDefaults parameters) :
    Option (PositionalDefaults (fixedPrefix parameters)) := do
  let some (.local _) := parameters.slots.getLast? | none
  if defaults.integerSuffixProfile then
    if fits : defaults.values.length ≤ (fixedPrefix parameters).slots.length then
      some ⟨defaults.values, fits⟩
    else none
  else none

def required (defaults : PositionalDefaults parameters) : Nat :=
  parameters.slots.length - defaults.values.length

/-- Check the supplied count before writing slots. Explicit arguments occupy
the prefix. Only the corresponding omitted suffix uses saved values. -/
def complete (defaults : PositionalDefaults parameters) (supplied : List Value) : Except Failure (List Value) :=
  if supplied.length < defaults.required then
    .error (.defined (.positionalArity defaults.required supplied.length))
  else if parameters.slots.length < supplied.length then
    .error (.defined (.positionalArity parameters.slots.length supplied.length))
  else
    .ok (supplied ++ defaults.values.drop (supplied.length - defaults.required))

/-- Fill only fixed destinations, keeping the overflow separate for the
existing collector allocator. Too few fixed arguments fail before packing. -/
def splitCollector (defaults : PositionalDefaults parameters) (supplied : List Value) :
    Except Failure (List Value × List Value) :=
  (defaults.complete (supplied.take parameters.slots.length)).map
    fun fixed => (fixed, supplied.drop parameters.slots.length)

def bind (defaults : PositionalDefaults parameters) (supplied : List Value)
    (before : Environment layout) : Except Failure (Environment layout) :=
  (defaults.complete supplied).bind fun arguments => bindPositional parameters arguments before

end PositionalDefaults
end Silmaril.Languages.Python.Core.Closure.Call
