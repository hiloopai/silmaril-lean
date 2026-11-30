module

import Silmaril.Logic.Milawa.InitialTheory.Thms
import Silmaril.Logic.Milawa.Admission.Extension.Thms
import Silmaril.Logic.Milawa.Admission.Recursive.Thms
import Silmaril.Logic.Milawa.Admission.Skolem.Thms
import Silmaril.Logic.Milawa.Admission.Thms
import Silmaril.Logic.Milawa.Indexed.Thms
import Silmaril.ProofFormats.Milawa.Admission.Defs
import Silmaril.ProofFormats.Milawa.Admission.Receipt.Defs
meta import Silmaril.Logic.Milawa.InitialTheory.Defs
meta import Silmaril.Logic.Milawa.Admission.Extension.Defs
meta import Silmaril.Logic.Milawa.Admission.Recursive.Defs
meta import Silmaril.Logic.Milawa.Admission.Skolem.Defs
meta import Silmaril.Logic.Milawa.Indexed.Defs
meta import Silmaril.ProofFormats.Milawa.Admission.Defs

open Silmaril.Milawa Silmaril.Milawa.Admission

private abbrev ModeledState := {state : State // state.HasModel}

private def seed (source : String) : Except String ModeledState := do
  let state ← Wire.initialState source
  if exactSeed : state.context = InitialTheory.context then
    have model : state.HasModel := by
      let fallback : Interpretation := fun _ _ => .nil
      exact ⟨InitialTheory.interpretation fallback, exactSeed ▸ InitialTheory.context_valid fallback,
        InitialTheory.base_compatible fallback, InitialTheory.ordinal_compatible fallback⟩
    return ⟨state, model⟩
  else
    throw "decoded initial context differs from the proved seed"

private def defineStep (event : DefineEvent) (current : ModeledState) (next : State)
    (accepted : event.admit current.val = .ok next) : Except String (ModeledState × String) := do
  if present : event.equation ∈ current.val.context.axioms then
    have model : next.HasModel := by
      obtain ⟨prior, valid⟩ := current.property
      exact ⟨prior, event.admit_duplicate_model valid present accepted⟩
    return (⟨next, model⟩, "retained interpretation")
  else if nonrecursive : event.freshNonrecursive current.val then
    have model : next.HasModel := by
      obtain ⟨prior, valid⟩ := current.property
      exact ⟨event.extend prior, (event.admit_fresh_nonrecursive valid nonrecursive accepted).2.2.2⟩
    return (⟨next, model⟩, "extended interpretation")
  else if fresh : event.freshSignature current.val then
    if notPresent : Recursive.notEquation ∈ current.val.context.axioms then
      match compiled : Recursive.compile event with
      | .error reason => throw reason
      | .ok body =>
        have model : next.HasModel := by
          obtain ⟨prior, valid⟩ := current.property
          have checked := Recursive.compile_checked compiled
          have wf := Recursive.admitted_wellFounded valid checked accepted
          exact ⟨event.assign (Recursive.run event prior body wf) prior,
            (Recursive.admit_valid valid fresh checked notPresent accepted wf).2.2.2⟩
        return (⟨next, model⟩, "constructed recursive interpretation")
    else throw "initial NOT equation missing"
  else throw "DEFINE signature is not fresh in the prior model"

private def step (event : Event) (current : ModeledState) : Except String (ModeledState × String) := do
  match event with
  | .verify entry =>
    match indexed : (Event.verify entry).admitIndexed current.val with
    | .error reason => throw s!"VERIFY {entry.name}: {reason}"
    | .ok next =>
      have model : next.HasModel := by
        obtain ⟨prior, valid⟩ := current.property
        have accepted := ((Event.verify entry).admitIndexed_eq current.val).symm.trans indexed
        exact ⟨prior, Event.admit_valid (event := .verify entry) valid.1
          (fun _ => valid.2.1) (fun _ => valid.2.2) trivial accepted, valid.2⟩
      return (⟨next, model⟩, s!"VERIFY {entry.name}")
  | .define entry =>
    let label := s!"DEFINE {entry.name}: "
    match indexed : (Event.define entry).admitIndexed current.val with
    | .error reason => throw (label ++ reason)
    | .ok next =>
      have accepted := ((Event.define entry).admitIndexed_eq current.val).symm.trans indexed
      let (after, action) ← (defineStep entry current next accepted).mapError (label ++ ·)
      return (after, label ++ action)
  | .skolem entry =>
    let label := s!"SKOLEM {entry.name}: "
    match accepted : entry.admit current.val with
    | .error reason => throw (label ++ reason)
    | .ok next =>
      if fresh : entry.freshSignature current.val then
        return (⟨next, entry.admit_hasModel current.property fresh accepted⟩,
          label ++ "constructed a proof-only witness model")
      else throw (label ++ "signature is not fresh in the prior model")

private def summary (current : ModeledState) (count : Nat) : IO Unit := do
  let ctx := current.val.context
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
    let (updated, label) ← IO.ofExcept ((step event current).mapError (s!"event {index}: " ++ ·))
    IO.println s!"event {index} {label}"
    current := updated
    cursor := tail
  summary current count
  return 0

private def replayReconstructed (source root : System.FilePath) : IO UInt32 := do
  let mut current ← IO.ofExcept (seed (← IO.FS.readFile source))
  let lines ← IO.FS.lines (root / "history.events")
  let out ← IO.getStdout
  for i in [:lines.size] do
    let decoded ← Wire.readStagedEvent root lines[i]!
    match decoded >>= fun (_, event) => step event current with
    | .error reason =>
      summary current i
      IO.eprintln s!"blocked {i + 1}: {reason}"
      return 1
    | .ok (updated, label) =>
      current := updated
      out.putStrLn s!"event {i + 1} {label}"
      out.flush
  Wire.writeStateReceipt root current.val
  summary current lines.size
  return 0

public def main (args : List String) : IO UInt32 := do
  match args with
  | [source, "--reconstructed", root] => replayReconstructed source root
  | [source, events, limit] => replayInline source events limit
  | _ => throw (IO.userError "expected verified source and staged history or mirror and count")
