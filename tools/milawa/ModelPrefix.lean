module

import Silmaril.Logic.Milawa.InitialTheory.Thms
import Silmaril.Logic.Milawa.Admission.Extension.Thms
import Silmaril.Logic.Milawa.Admission.Recursive.Thms
import Silmaril.Logic.Milawa.Admission.Skolem.Thms
import Silmaril.Logic.Milawa.Admission.Thms
import Silmaril.Logic.Milawa.Indexed.Thms
import Silmaril.Logic.Milawa.FirstSwitch.Thms
import Silmaril.ProofFormats.Milawa.FirstSwitch.Defs
import Silmaril.ProofFormats.Milawa.Admission.Defs
import Silmaril.ProofFormats.Milawa.Admission.Receipt.Defs
meta import Silmaril.Logic.Milawa.InitialTheory.Defs
meta import Silmaril.Logic.Milawa.Admission.Extension.Defs
meta import Silmaril.Logic.Milawa.Admission.Recursive.Defs
meta import Silmaril.Logic.Milawa.Admission.Skolem.Defs
meta import Silmaril.Logic.Milawa.Indexed.Defs
meta import Silmaril.ProofFormats.Milawa.FirstSwitch.Defs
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
    (admitted : ∃ proofs, { event with appeals := proofs }.admit current.val = .ok next) :
    Except String { _label : String // next.HasModel } := do
  if present : event.equation ∈ current.val.context.axioms then
    have model : next.HasModel := by
      obtain ⟨prior, valid⟩ := current.property
      obtain ⟨proofs, accepted⟩ := admitted
      exact ⟨prior, DefineEvent.admit_duplicate_model (event := { event with appeals := proofs })
        valid present accepted⟩
    return ⟨"retained interpretation", model⟩
  else if nonrecursive : event.freshNonrecursive current.val then
    have model : next.HasModel := by
      obtain ⟨prior, valid⟩ := current.property
      obtain ⟨proofs, accepted⟩ := admitted
      let witnessed := { event with appeals := proofs }
      exact ⟨witnessed.extend prior,
        (witnessed.admit_fresh_nonrecursive valid nonrecursive accepted).2.2.2⟩
    return ⟨"extended interpretation", model⟩
  else if fresh : event.freshSignature current.val then
    if notPresent : Recursive.notEquation ∈ current.val.context.axioms then
      match compiled : Recursive.compile event with
      | .error reason => throw reason
      | .ok body =>
        have model : next.HasModel := by
          obtain ⟨prior, valid⟩ := current.property
          obtain ⟨proofs, accepted⟩ := admitted
          let witnessed := { event with appeals := proofs }
          have checked : Recursive.profile witnessed body = true := Recursive.compile_checked compiled
          have wf := Recursive.admitted_wellFounded valid checked accepted
          exact ⟨witnessed.assign (Recursive.run witnessed prior body wf) prior,
            (Recursive.admit_valid (event := witnessed) valid fresh checked notPresent accepted wf).2.2.2⟩
        return ⟨"constructed recursive interpretation", model⟩
    else throw "initial NOT equation missing"
  else throw "DEFINE signature is not fresh in the prior model"

private theorem verifyModel {prior next : State} {entry : VerifyEvent}
    (model : prior.HasModel) (accepted : (Event.verify entry).admit prior = .ok next) :
    next.HasModel := by
  obtain ⟨interpret, valid⟩ := model
  exact ⟨interpret, Event.admit_valid (event := .verify entry) valid.1
    (fun _ => valid.2.1) (fun _ => valid.2.2) trivial accepted, valid.2⟩

private def advance (event : Event) (current : ModeledState) (next : State)
    (accepted : event.admit current.val = .ok next) : Except String { _label : String // next.HasModel } := do
  match kind : event with
  | .verify entry =>
    have checked : (Event.verify entry).admit current.val = .ok next := by simpa only [kind] using accepted
    return ⟨s!"VERIFY {entry.name}", verifyModel current.property checked⟩
  | .define entry =>
    let label := s!"DEFINE {entry.name}: "
    have checked : entry.admit current.val = .ok next := by
      simpa only [kind, Event.admit, Event.admitWith] using accepted
    have witnessed : ∃ proofs, { entry with appeals := proofs }.admit current.val = .ok next :=
      ⟨entry.appeals, by cases entry; exact checked⟩
    let ⟨action, model⟩ ← (defineStep entry current next witnessed).mapError (label ++ ·)
    return ⟨label ++ action, model⟩
  | .skolem entry =>
    let label := s!"SKOLEM {entry.name}: "
    have checked : entry.admit current.val = .ok next := by
      simpa only [kind, Event.admit, Event.admitWith] using accepted
    if fresh : entry.freshSignature current.val then
      return ⟨label ++ "constructed a proof-only witness model",
        entry.admit_hasModel current.property fresh checked⟩
    else throw (label ++ "signature is not fresh in the prior model")

private def admitIndexed (event : Event) (state : State) : FirstSwitch.CheckedAdmission event state :=
  match checked : event.admitIndexed state with
  | .error reason => .error reason
  | .ok next => .ok ⟨next, (event.admitIndexed_eq state).symm.trans checked⟩

private def step (event : Event) (current : ModeledState) : Except String (ModeledState × String) := do
  let ⟨next, checked⟩ ← admitIndexed event current.val
  let ⟨label, model⟩ ← advance event current next checked
  return (⟨next, model⟩, label)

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

private abbrev ModeledSwitch := {state : FirstSwitch.State // state.history.HasModel}

private def predecessorStep (current : ModeledSwitch) (raw : FirstSwitch.RawCommand) :
    Except String (ModeledSwitch × String) := do
  let event ← Wire.decodeStandaloneHistoryEventWith Wire.decodeLevel2Appeal Wire.decodeAppealList raw.header raw.proof
  let ⟨next, checked⟩ ← current.val.admitPredecessorWith raw event admitIndexed
  let ⟨label, model⟩ ← advance event ⟨current.val.history, current.property⟩ next.history checked
  return (⟨next, model⟩, label)

private def switchStep (current : ModeledSwitch) (raw : FirstSwitch.RawCommand) :
    Except String ModeledSwitch := do
  let name ← Wire.switchName raw
  match checked : current.val.switch name with
  | .error reason => throw reason
  | .ok next => return ⟨next, FirstSwitch.switch_hasModel current.property checked⟩

private def graphStep (current : ModeledSwitch) (command : Wire.Level2Command) :
    Except String (ModeledSwitch × String) := do
  match command with
  | .verify raw statement dag =>
    match checked : current.val.admitDagVerify raw statement dag with
    | .error reason => throw reason
    | .ok next =>
      have model : next.history.HasModel := by
        obtain ⟨_, verified⟩ := FirstSwitch.dag_verify_refines checked
        exact verifyModel current.property verified
      return (⟨next, model⟩, "checked graph")
  | .define definition dag =>
    match checked : current.val.admitDagDefine definition dag with
    | .error reason => throw reason
    | .ok next =>
      let ⟨label, model⟩ ← defineStep definition ⟨current.val.history, current.property⟩
        next.history (FirstSwitch.dag_define_refines checked)
      return (⟨next, model⟩, label)

private def eventTag (header : Object) : String :=
  match header with
  | .cons (.symbol tag) (.cons (.symbol name) _) => s!"{tag} {name}"
  | _ => "malformed event"

private def successorStep (root : System.FilePath) (current : ModeledSwitch) (line : String)
    (fidelity : Bool := false) : IO (Except String (ModeledSwitch × String)) := do
  match Wire.readStandaloneCommand line with
  | .error reason => return .error reason
  | .ok (header, path) =>
    if fidelity && !(FirstSwitch.RawCommand.mk header path none).isFidelity "LEVEL3.PROOFP" then
      return .error "expected the exact Level 3 fidelity formula"
    match path with
    | some file =>
      let proof ← Wire.readStagedProofText root file
      return do
        let (next, action) ← graphStep current (← Wire.decodeLevel2Command header file (← proof))
        return (next, s!"{eventTag header}: {action}")
    | none =>
      return do
        let event ← Wire.decodeStandaloneHistoryEvent header none
        let .skolem witness := event | throw "expected a Level 2 proof file or a SKOLEM"
        let ⟨next, checked⟩ ← FirstSwitch.admitBaseline (.skolem witness) current.val.history
        let ⟨label, model⟩ ← advance (.skolem witness) ⟨current.val.history, current.property⟩ next checked
        return (⟨{ current.val with history := next }, model⟩, label)

private def rejectControl {α : Type} (label : String) (result : Except String α) (expected : String) : IO Unit :=
  match result with
  | .error reason =>
    if reason = expected then IO.println s!"{label}: rejected ({reason})"
    else throw (IO.userError s!"{label}: unexpected rejection ({reason})")
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly accepted")

private def replaySwitch (source root : System.FilePath) (suffix : Bool) : IO UInt32 := do
  let initial ← IO.ofExcept (seed (← IO.FS.readFile source))
  let state := FirstSwitch.State.initial initial.val
  have model : state.history.HasModel := by
    obtain ⟨interpret, valid⟩ := initial.property
    exact ⟨interpret, ⟨valid.1.1, by simp [state, FirstSwitch.State.initial]⟩, valid.2⟩
  let mut current : ModeledSwitch := ⟨state, model⟩
  let lines ← IO.FS.lines (root / "history.events")
  if !(if suffix then 4612 < lines.size && lines.size ≤ 5657 else lines.size = 4612) then
    throw (IO.userError "expected the complete first switch and the requested source prefix")
  let out ← IO.getStdout
  for i in [:4610] do
    let raw ← Wire.readStagedCommand root lines[i]!
    match raw >>= predecessorStep current with
    | .error reason =>
      IO.eprintln s!"blocked {i + 1}: {reason}"
      return 1
    | .ok (updated, label) =>
      current := updated
      out.putStrLn s!"event {i + 1} {label}"
      out.flush
  if !FirstSwitch.hasPinnedDelegateBodies current.val.history then
    IO.eprintln "blocked 4612: checker delegates differ from the pinned flag or step body"
    return 1
  let switch ← IO.ofExcept (← Wire.readStagedCommand root lines[4611]!)
  let #[controlLine] ← IO.FS.lines (root / "commute-or-control.events")
    | throw (IO.userError "expected one successor control")
  let control ← IO.ofExcept (← Wire.readStagedCommand root controlLine)
  rejectControl "omitted fidelity VERIFY" (switchStep current switch)
    "the exact fidelity formula has not been verified by the predecessor"
  rejectControl "predecessor control" (predecessorStep current control) "VERIFY proof rejected"
  let fidelity ← Wire.readStagedCommand root lines[4610]!
  match fidelity >>= predecessorStep current with
  | .error reason =>
    IO.eprintln s!"blocked 4611: {reason}"
    return 1
  | .ok (verified, label) =>
    out.putStrLn s!"event 4611 {label}"
    match switchStep verified switch with
    | .error reason =>
      IO.eprintln s!"blocked 4612: {reason}"
      return 1
    | .ok successor =>
      current := successor
      out.putStrLn s!"event 4612 {eventTag switch.header}"
      let _ ← IO.ofExcept (← successorStep root successor controlLine)
      out.putStrLn "successor control: accepted by the modeled graph checker in a discarded state"
      out.flush
      for i in [4612:lines.size] do
        match ← successorStep root current lines[i]! (i + 1 == 5657) with
        | .error reason =>
          IO.eprintln s!"blocked {i + 1}: {reason}"
          return 1
        | .ok (updated, label) =>
          current := updated
          out.putStrLn s!"event {i + 1} {label}"
          out.flush
      Wire.writeStateReceipt root current.val.history
      summary ⟨current.val.history, current.property⟩ lines.size
      return 0

public def main (args : List String) : IO UInt32 := do
  match args with
  | [source, "--reconstructed", root] => replayReconstructed source root
  | [source, "--first-switch", root] => replaySwitch source root false
  | [source, "--level3-prefix", root] => replaySwitch source root true
  | [source, events, limit] => replayInline source events limit
  | _ => throw (IO.userError "expected verified source and staged history or mirror and count")
