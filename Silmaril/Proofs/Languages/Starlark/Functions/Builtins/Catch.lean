module

public import Silmaril.Languages.Starlark.Functions.Builtins.Catch.Operational.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Catch

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.Iteration (finishState restoreIterators)
open Silmaril.Languages.Starlark.Functions (Actual)
open Silmaril.Languages.Starlark.Functions.Builtins.Catch

theorem finishesWith_iff (observe : Error → Option (Array UInt8)) (input out : Outcome Value) :
    FinishesWith observe input out ↔ finishWith observe input = out := by
  constructor
  · intro h
    cases h with
    | returned => rfl
    | delivered text bounded => simp [finishWith, text, bounded]
    | tooLarge text large => simp [finishWith, text, Nat.not_le.mpr large]
    | propagated missing => simp [finishWith, missing]
  · rintro rfl
    cases input with
    | ok => exact .returned
    | error err state =>
      cases text : observe err with
      | none => simpa [finishWith, text] using (FinishesWith.propagated (state := state) text)
      | some bytes =>
        by_cases bounded : bytes.size ≤ sequenceSizeLimit
        · simpa [finishWith, text, bounded] using (FinishesWith.delivered (state := state) text bounded)
        · simpa [finishWith, text, bounded] using (FinishesWith.tooLarge (state := state) text (Nat.lt_of_not_ge bounded))

theorem runWith_eq_of_runsWith {observe : State → Error → Option (Array UInt8)}
    {calls : Value → State → Outcome Value → Prop} {callback : Value → Meaning Value}
    (sound : ∀ fn state out, calls fn state out → callback fn state = out)
    {actual : Actual} {state : State} {out : Outcome Value} (h : RunsWith observe calls actual state out) :
    runWith observe callback actual state = out := by
  cases h with
  | rejected invalid => simp [runWith, invalid]
  | called ready reached finished =>
    simpa only [runWith, ready, sound _ _ _ reached] using (finishesWith_iff ..).mp finished

theorem runsWith_of_runWith {observe : State → Error → Option (Array UInt8)}
    {calls : Value → State → Outcome Value → Prop} {callback : Value → Meaning Value}
    (complete : ∀ fn state, calls fn state (callback fn state)) (actual : Actual) (state : State) :
    RunsWith observe calls actual state (runWith observe callback actual state) := by
  cases ready : unpack actual with
  | error err => simpa [runWith, ready] using (RunsWith.rejected (observe := observe) (callback := calls) (state := state) ready)
  | ok fn =>
    simp only [runWith, ready]
    exact .called ready (complete fn state) ((finishesWith_iff ..).mpr rfl)

theorem finishWith_retains (observe : Error → Option (Array UInt8)) (input : Outcome Value) :
    finishState (finishWith observe input) = finishState input := by
  cases input with
  | ok => rfl
  | error err state =>
    cases text : observe err with
    | none => simp [finishWith, text]
    | some bytes =>
      simp only [finishWith, text]
      split <;> rfl

theorem runWith_retains (observe : State → Error → Option (Array UInt8))
    (callback : Value → Meaning Value) (actual : Actual) (state : State)
    {fn : Value} (ready : unpack actual = .ok fn) :
    finishState (runWith observe callback actual state) =
      { finishState (callback fn state) with iterators := state.iterators } := by
  simp only [runWith, ready, finishWith_retains]
  cases callback fn state <;> rfl

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Catch
