module

public import Silmaril.Languages.Starlark.Functions.Builtins.Catch.Observation.Defs

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.Catch

open Lists
open Lists.Iteration (restoreIterators)

inductive FinishesWith (observe : Error → Option (Array UInt8)) : Outcome Lists.Value → Outcome Lists.Value → Prop where
  | returned {value : Lists.Value} {state : State} :
      FinishesWith observe (.ok value state) (.ok (.scalar .none) state)
  | delivered {err : Error} {state : State} {bytes : Array UInt8} :
      observe err = some bytes → bytes.size ≤ sequenceSizeLimit →
      FinishesWith observe (.error err state) (.ok (Lists.Value.ofStringBytes bytes) state)
  | tooLarge {err : Error} {state : State} {bytes : Array UInt8} :
      observe err = some bytes → sequenceSizeLimit < bytes.size →
      FinishesWith observe (.error err state) (.error (.sequenceSizeLimit bytes.size) state)
  | propagated {err : Error} {state : State} : observe err = none →
      FinishesWith observe (.error err state) (.error err state)

abbrev Finishes := FinishesWith errorBytes?

inductive RunsWith (observe : State → Error → Option (Array UInt8))
    (callback : Lists.Value → State → Outcome Lists.Value → Prop)
    (actual : Actual) (state : State) : Outcome Lists.Value → Prop where
  | rejected {err : Error} : unpack actual = .error err → RunsWith observe callback actual state (.error err state)
  | called {fn : Lists.Value} {reached out : Outcome Lists.Value} :
      unpack actual = .ok fn → callback fn state reached →
      FinishesWith (observe state) (restoreIterators state.iterators reached) out → RunsWith observe callback actual state out

abbrev Runs := RunsWith (fun _ => errorBytes?)

end Silmaril.Languages.Starlark.Functions.Builtins.Catch
