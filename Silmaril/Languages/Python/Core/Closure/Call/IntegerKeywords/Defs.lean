module

public import Silmaril.Languages.Python.Core.Closure.Call.PositionalDefaults.Defs

/-! # Bounded captured inputs for the fixed positional-or-keyword binder

These inputs are already evaluated exact integers. Binding writes no frame
and allocates nothing: it prepares, in declaration order, a full vector for
the existing fixed-layout binder. Failure here is a profile refusal, not a
Python argument diagnostic. -/

@[expose] public section
namespace Silmaril.Languages.Python.Core.Closure.Call.IntegerKeywords

structure Actuals where
  positionals : List Int
  keywords : List (String × Int)
  deriving Repr, DecidableEq

def Actuals.supplied (actuals : Actuals) (names : List String) : List (String × Int) :=
  names.zip actuals.positionals ++ actuals.keywords

def Actuals.valid (actuals : Actuals) (names : List String) (defaults : List Int) : Bool :=
  decide (actuals.positionals.length ≤ names.length ∧ defaults.length ≤ names.length) &&
  decide names.Nodup && decide ((actuals.supplied names).map Prod.fst).Nodup &&
  actuals.keywords.all (fun actual => names.contains actual.1)

/-- Pair each slot with its omission value, if it has one. Explicitly
supplied values always win, including overrides within the saved suffix. -/
def slotValue {α : Type} (supplied : List (String × α)) (slot : String × Option α) : Option α :=
  (supplied.lookup slot.1).or slot.2

def slots {α : Type} (names : List String) (defaults : List α) : List (String × Option α) :=
  names.zip (List.replicate (names.length - defaults.length) none ++ defaults.map some)

def prepare? (names : List String) (defaults : List Int) (actuals : Actuals) : Option (List Int) :=
  if actuals.valid names defaults then
    (slots names defaults).mapM (slotValue (actuals.supplied names))
  else none

end Silmaril.Languages.Python.Core.Closure.Call.IntegerKeywords
