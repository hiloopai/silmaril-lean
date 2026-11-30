module

import Silmaril.Logic.Milawa.InitialTheory.Thms
import Silmaril.Logic.Milawa.Admission.Extension.Thms
import Silmaril.ProofFormats.Milawa.Admission.Defs
meta import Silmaril.Logic.Milawa.InitialTheory.Defs
meta import Silmaril.Logic.Milawa.Admission.Extension.Defs
meta import Silmaril.ProofFormats.Milawa.Admission.Defs

open Silmaril.Milawa Silmaril.Milawa.Admission

private structure ModeledState where
  state : State
  interpret : Interpretation
  valid : state.ValidModel interpret

private def seed (source : String) : Except String ModeledState := do
  let state ← Wire.initialState source
  if exactSeed : state.context = InitialTheory.context then
    let fallback : Interpretation := fun _ _ => .nil
    let valid := InitialTheory.context_valid fallback
    return ⟨state, InitialTheory.interpretation fallback, exactSeed ▸ valid,
      InitialTheory.base_compatible fallback, InitialTheory.ordinal_compatible fallback⟩
  else
    throw "decoded initial context differs from the proved seed"

private def step (event : Event) (current : ModeledState) : Except String ModeledState :=
  match accepted : event.admitNonrecursive current.state current.interpret with
  | .error reason => .error reason
  | .ok (next, updated) => .ok ⟨next, updated, Event.admitNonrecursive_sound current.valid accepted⟩

public def main (args : List String) : IO Unit := do
  let [source, events, limit] := args | throw (IO.userError "expected source, inline mirror and count")
  let some count := limit.toNat? | throw (IO.userError "invalid event count")
  if count < 1 || count > 100 then throw (IO.userError "event count outside 1..100")
  let mut current ← IO.ofExcept (seed (← IO.FS.readFile source))
  let mut cursor ← IO.ofExcept (Wire.openInline (← IO.FS.readFile events))
  for index in [1 : count + 1] do
    let (raw, tail) ← IO.ofExcept (cursor.next.mapError (s!"event {index}: " ++ ·))
    let event ← IO.ofExcept ((Wire.decodeHistoryEvent raw).mapError (s!"event {index}: " ++ ·))
    let updated ← IO.ofExcept ((step event current).mapError (s!"event {index}: " ++ ·))
    if let .define defn := event then
      let action := if defn.equation ∈ current.state.context.axioms then "retained" else "extended"
      IO.println s!"event {index} DEFINE {defn.name}: {action} interpretation"
    current := updated
    cursor := tail
  let ctx := current.state.context
  IO.println s!"modeled {count} ordered events: {ctx.arities.length} arities, {ctx.axioms.length} axioms, {ctx.theorems.length} theorems"
