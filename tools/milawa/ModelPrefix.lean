module

import Silmaril.Logic.Milawa.InitialTheory.Thms
import Silmaril.Logic.Milawa.Admission.Extension.Thms
import Silmaril.Logic.Milawa.Admission.Recursive.Thms
import Silmaril.ProofFormats.Milawa.Admission.Defs
meta import Silmaril.Logic.Milawa.InitialTheory.Defs
meta import Silmaril.Logic.Milawa.Admission.Extension.Defs
meta import Silmaril.Logic.Milawa.Admission.Recursive.Defs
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

private def recursiveStep (event : DefineEvent) (current : ModeledState) :
    Except String ModeledState := do
  if fresh : event.freshSignature current.state then
    if notPresent : Recursive.notEquation ∈ current.state.context.axioms then
      match compiled : Recursive.compile event with
      | .error reason => throw reason
      | .ok body =>
        match accepted : event.admit current.state with
        | .error reason => throw reason
        | .ok next =>
          have checked := Recursive.compile_checked compiled
          have wf := Recursive.admitted_wellFounded current.valid checked accepted
          let updated := event.assign (Recursive.run event current.interpret body wf) current.interpret
          have valid := Recursive.admit_valid current.valid fresh checked notPresent accepted wf
          return ⟨next, updated, valid.2.2.2⟩
    else throw "initial NOT equation missing"
  else throw "recursive signature is not fresh"

private def summary (current : ModeledState) (count : Nat) : IO Unit := do
  let ctx := current.state.context
  IO.println s!"modeled {count} ordered events: {ctx.arities.length} arities, {ctx.axioms.length} axioms, {ctx.theorems.length} theorems"

private def replayInline (source : System.FilePath) (events : System.FilePath) (limit : String) :
    IO UInt32 := do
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
  summary current count
  return 0

private def reconstructedStep (event : Event) (current : ModeledState) :
    Except String (ModeledState × Bool) := do
  if let .define defn := event then
    if defn.equation ∉ current.state.context.axioms && defn.body.mentions defn.name then
      let after ← (recursiveStep defn current).mapError (s!"DEFINE {defn.name}: " ++ ·)
      return (after, true)
  return (← step event current, false)

private def replayReconstructed (source root : System.FilePath) : IO UInt32 := do
  let mut current ← IO.ofExcept (seed (← IO.FS.readFile source))
  let lines ← IO.FS.lines (root / "history.events")
  for i in [:lines.size] do
    let decoded ← Wire.readStagedEvent root lines[i]!
    let advanced := decoded >>= fun (_, event) =>
      (reconstructedStep event current).map (event, ·)
    match advanced with
    | .error reason =>
      summary current i
      IO.eprintln s!"blocked {i + 1}: {reason}"
      return 1
    | .ok (event, updated, recursive) =>
      if let .define defn := event then
        let action := if defn.equation ∈ current.state.context.axioms then "retained"
          else if recursive then "constructed recursive" else "extended"
        let out ← IO.getStdout
        out.putStrLn s!"event {i + 1} DEFINE {defn.name}: {action} interpretation"
        out.flush
      current := updated
  summary current lines.size
  return 0

public def main (args : List String) : IO UInt32 := do
  match args with
  | [source, "--reconstructed", root] => replayReconstructed source root
  | [source, events, limit] => replayInline source events limit
  | _ => throw (IO.userError "expected verified source and staged history or mirror and count")
