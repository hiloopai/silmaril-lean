module

import Silmaril.Logic.Milawa.InitialTheory.Thms
import Silmaril.Logic.Milawa.Admission.Extension.Thms
import Silmaril.Logic.Milawa.Admission.Recursive.Thms
import Silmaril.Logic.Milawa.Admission.Skolem.Thms
import Silmaril.Logic.Milawa.Admission.Thms
import Silmaril.Logic.Milawa.Indexed.Thms
import Silmaril.Logic.Milawa.FirstSwitch.Thms
import Silmaril.Logic.Milawa.SecondSwitch.Thms
import Silmaril.Logic.Milawa.ThirdSwitch.Thms
import Silmaril.ProofFormats.Milawa.ThirdSwitch.Defs
import Silmaril.ProofFormats.Milawa.Admission.Defs
import Silmaril.ProofFormats.Milawa.Admission.Receipt.Defs
meta import Silmaril.Logic.Milawa.InitialTheory.Defs
meta import Silmaril.Logic.Milawa.Admission.Extension.Defs
meta import Silmaril.Logic.Milawa.Admission.Recursive.Defs
meta import Silmaril.Logic.Milawa.Admission.Skolem.Defs
meta import Silmaril.Logic.Milawa.Indexed.Defs
meta import Silmaril.ProofFormats.Milawa.ThirdSwitch.Defs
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

private theorem verifyWitnessModel {prior next : State} {statement : Formula}
    (model : prior.HasModel)
    (witness : ∃ appeal, (Event.verify ⟨"", statement, appeal⟩).admit prior = .ok next) :
    next.HasModel := by
  obtain ⟨_, checked⟩ := witness
  exact verifyModel model checked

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

/-- A checked installation can change the stage representation while preserving its history. -/
private def installWithModel {α : Type} (history : α → State) (before : ModeledState)
    (install : Except String α)
    (preserves : ∀ next, install = .ok next → history next = before.val) :
    Except String { next : α // (history next).HasModel } :=
  match install with
  | .error reason => .error reason
  | .ok next => .ok ⟨next, (preserves next rfl).symm ▸ before.property⟩

private def switchStep (current : ModeledSwitch) (raw : FirstSwitch.RawCommand) :
    Except String ModeledSwitch := do
  let name ← Wire.switchName raw
  installWithModel FirstSwitch.State.history ⟨current.val.history, current.property⟩
    (current.val.switch name) (fun _ accepted => by
      rw [(FirstSwitch.switch_authorized accepted).2.2.2.2.2.2.2])

private theorem graphVerifyModel {state next : FirstSwitch.State} {raw : FirstSwitch.RawCommand}
    {statement : Formula} {dag : Level2.Dag} (model : state.history.HasModel)
    (checked : state.admitDagVerify raw statement dag = .ok next) : next.history.HasModel :=
  verifyWitnessModel model (FirstSwitch.dag_verify_refines checked)

private def graphStep (current : ModeledSwitch) (command : Wire.Level2Command) :
    Except String (ModeledSwitch × String) := do
  match command with
  | .verify raw statement dag =>
    match checked : current.val.admitDagVerify raw statement dag with
    | .error reason => throw reason
    | .ok next => return (⟨next, graphVerifyModel current.property checked⟩, "checked graph")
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
    (index : Nat) : IO (Except String (ModeledSwitch × String)) := do
  match Wire.readStandaloneCommand line with
  | .error reason => return .error reason
  | .ok (header, path) =>
    if index == 5657 && !(FirstSwitch.RawCommand.mk header path none).isFidelity "LEVEL3.PROOFP" then
      return .error "expected the exact Level 3 fidelity formula"
    if let .error reason := Wire.checkLevel3DefinitionRecord index header path then
      return .error reason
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

private abbrev ModeledRestricted := { state : SecondSwitch.Restricted // state.history.HasModel }

private def level3Verify (state : ModeledRestricted) (raw : FirstSwitch.RawCommand)
    (statement : Formula) (proof : Level3.Proof) : Except String ModeledRestricted :=
  match accepted : state.val.verify raw statement proof with
  | .error reason => .error reason
  | .ok next =>
    .ok ⟨⟨next⟩, verifyWitnessModel state.property (SecondSwitch.restricted_verify_refines accepted)⟩

private def finishSecondSwitch (root : System.FilePath) (current : ModeledSwitch)
    (lines : Array String) (out : IO.FS.Stream) : IO (Except String ModeledRestricted) := do
  let (header, path) ← IO.ofExcept (Wire.readStandaloneCommand lines[5656]!)
  let switch ← IO.ofExcept (← Wire.readStagedCommand root lines[5657]!)
  let #[controlLine] ← IO.FS.lines (root / "reflexivity-control.events")
    | throw (IO.userError "expected one reflexivity control")
  let (controlHeader, controlPath) ← IO.ofExcept (Wire.readStandaloneCommand controlLine)
  let some controlName := controlPath | throw (IO.userError "missing reflexivity control proof path")
  let controlText ← IO.ofExcept (← Wire.readStagedProofText root controlName)
  let (control, controlDag) ← IO.ofExcept (Wire.readReflexivityControl ⟨controlHeader, controlPath, none⟩ controlText)
  let statement := Level3.reflexivityAxiom
  rejectControl "omitted Level 3 fidelity VERIFY"
    (({ state := current.val } : SecondSwitch.Predecessor).install switch)
    "the exact Level 3 fidelity formula has not been verified by Level 2"
  rejectControl "Level 2 predecessor reflexivity control"
    (current.val.admitDagVerify control statement controlDag.dag) "VERIFY has no checked Level 1 witness"
  let some fidelityPath := path | throw (IO.userError "missing Level 3 fidelity proof path")
  let input ← Wire.readStagedProofText root fidelityPath
  match input >>= fun text => Wire.readLevel2Dag text false with
  | .error reason => return .error s!"blocked 5657: {reason}"
  | .ok (proof, dag) =>
    let raw : FirstSwitch.RawCommand := ⟨header, path, some proof⟩
    match accepted : SecondSwitch.verifyFidelity current.val raw dag with
    | .error reason => return .error s!"blocked 5657: {reason}"
    | .ok verified =>
      let before : ModeledState := ⟨verified.state.history,
        graphVerifyModel current.property (SecondSwitch.verifyFidelity_refines accepted)⟩
      out.putStrLn s!"event 5657 {eventTag header}"
      match installWithModel SecondSwitch.Restricted.history before (verified.install switch)
          (fun _ checked => (SecondSwitch.install_authorized checked).2.2.2.2.2.2) with
      | .error reason => return .error s!"blocked 5658: {reason}"
      | .ok successor =>
        out.putStrLn s!"event 5658 {eventTag switch.header}"
        let _ ← IO.ofExcept (level3Verify successor control statement controlDag)
        out.putStrLn "Level 3 successor reflexivity control: accepted with model preservation in a discarded state"
        out.flush
        return .ok successor

private def level3Step (root : System.FilePath) (current : ModeledRestricted) (line : String)
    (index : Nat) : IO (Except String (ModeledRestricted × String)) := do
  match Wire.readStandaloneCommand line with
  | .error reason => return .error reason
  | .ok (_, none) => return .error "expected a Level 4 proof path"
  | .ok (header, some path) =>
    let input ← Wire.readStagedProofText root path
    return do
      if index == 6822 && (header != ThirdSwitch.fidelityHeader || path != ThirdSwitch.fidelityPath) then
        throw "expected the exact Level 4 fidelity record"
      let command ← Wire.decodeLevel3Command header path (← input)
      let label := eventTag header
      match command with
      | .verify raw statement proof =>
        return (← level3Verify current raw statement proof, s!"{label}: checked graph")
      | .define definition proof =>
        match checked : current.val.define definition proof with
        | .error reason => throw reason
        | .ok next =>
          let ⟨action, model⟩ ← defineStep definition ⟨current.val.history, current.property⟩
            next.history (SecondSwitch.restricted_define_refines checked)
          return (⟨next, model⟩, s!"{label}: {action} ({proof.dag.roots.length} ordered roots)")

/-- The live 5,721 state is shared by both pinned streams. Try its literal
next proof path before consuming the separately authenticated repair. -/
private def checkLiteralFailure (root : System.FilePath) (repaired : String) : IO Unit := do
  let #[literal] ← IO.FS.lines (root / "level4-literal-failure.events")
    | throw (IO.userError "expected the one pinned literal failure record")
  let (header, path) ← IO.ofExcept (Wire.readStandaloneCommand literal)
  let (repairedHeader, repairedPath) ← IO.ofExcept (Wire.readStandaloneCommand repaired)
  let missing := "Proofs/level4/admit-definition-of-not.proofs"
  if header != repairedHeader || path != some missing ||
      repairedPath != some "Proofs/level4-reconstructed/admit-definition-of-not.proofs" then
    throw (IO.userError "literal record does not match the first pinned repair")
  try
    let _ ← IO.FS.readFile (root / missing)
    throw (IO.userError "literal Level 4 admission unexpectedly has proof bytes")
  catch
    | .noFileOrDirectory .. => IO.println s!"literal control 5722 {eventTag header}: missing {missing}"
    | error => throw error

private def replayLevel3 (root : System.FilePath) (initial : ModeledRestricted)
    (lines : Array String) (bound : Nat) (out : IO.FS.Stream) : IO (Except String ModeledRestricted) := do
  let mut current := initial
  for i in [5658:bound] do
    if i + 1 == 5722 then checkLiteralFailure root lines[i]!
    match ← level3Step root current lines[i]! (i + 1) with
    | .error reason => return .error s!"blocked {i + 1}: {reason}"
    | .ok (next, label) =>
      current := next
      out.putStrLn s!"event {i + 1} {label}"
      out.flush
  return .ok current

private def finishThirdSwitch (root : System.FilePath) (current : ModeledRestricted)
    (lines : Array String) (out : IO.FS.Stream) : IO (Except String ModeledState) := do
  let pins ← IO.ofExcept (Wire.readLevel4DefinitionPins (← IO.FS.lines (root / "level4-definitions.events")))
  let (header, path) ← IO.ofExcept (Wire.readStandaloneCommand lines[6821]!)
  let switch ← IO.ofExcept (← Wire.readStagedCommand root lines[6822]!)
  let #[controlLine] ← IO.FS.lines (root / "standardize-negative-control.events")
    | throw (IO.userError "expected one standardize-negative control")
  let (controlHeader, controlPath) ← IO.ofExcept (Wire.readStandaloneCommand controlLine)
  let some controlName := controlPath | throw (IO.userError "missing standardize-negative control path")
  let controlText ← IO.ofExcept (← Wire.readStagedProofText root controlName)
  let (control, controlProof) ← IO.ofExcept (Wire.readStandardizeNegativeControl
    ⟨controlHeader, controlPath, none⟩ controlText)
  rejectControl "omitted Level 4 fidelity VERIFY"
    (({ state := current.val } : ThirdSwitch.Predecessor).install switch pins)
    "the exact Level 4 fidelity formula has not been verified by Level 3"
  let some fidelityPath := path | return .error "blocked 6822: missing Level 4 fidelity proof path"
  let input ← Wire.readStagedProofText root fidelityPath
  match input >>= fun text => Wire.readLevel3Dag text false with
  | .error reason => return .error s!"blocked 6822: {reason}"
  | .ok (raw, proof) =>
    let command : FirstSwitch.RawCommand := ⟨header, path, some raw⟩
    match accepted : ThirdSwitch.verifyFidelity current.val command proof with
    | .error reason => return .error s!"blocked 6822: {reason}"
    | .ok verified =>
      have checked := ThirdSwitch.verifyFidelity_refines accepted
      let before : ModeledState := ⟨verified.state.history,
        verifyWitnessModel current.property (SecondSwitch.restricted_verify_refines checked)⟩
      out.putStrLn s!"event 6822 {eventTag header}"
      let statement := Wire.standardizeNegativeStatement
      rejectControl "Level 3 predecessor standardize-negative control"
        (verified.state.verify control statement controlProof) "VERIFY has no checked Level 1 witness"
      match installWithModel ThirdSwitch.Restricted.history before (verified.install switch pins)
          (fun _ installed => (ThirdSwitch.install_authorized installed).2.2.2.2.2) with
      | .error reason => return .error s!"blocked 6823: {reason}"
      | .ok successor =>
        out.putStrLn s!"event 6823 {eventTag switch.header}"
        match controlAccepted : successor.val.verify control statement controlProof with
        | .error reason => throw (IO.userError s!"Level 4 successor control: {reason}")
        | .ok next =>
          let _discarded : ModeledState := ⟨next, verifyWitnessModel successor.property
            (ThirdSwitch.restricted_verify_refines controlAccepted)⟩
          out.putStrLn "restricted Level 4 standardize-negative control: accepted with model preservation in a discarded state"
          out.flush
          return .ok ⟨successor.val.history, successor.property⟩

private inductive SwitchTarget where
  | first | level2Prefix | second | level3Prefix | third

private def replaySwitch (source root : System.FilePath) (target : SwitchTarget) : IO UInt32 := do
  let initial ← IO.ofExcept (seed (← IO.FS.readFile source))
  let state := FirstSwitch.State.initial initial.val
  have model : state.history.HasModel := by
    obtain ⟨interpret, valid⟩ := initial.property
    exact ⟨interpret, ⟨valid.1.1, by simp [state, FirstSwitch.State.initial]⟩, valid.2⟩
  let mut current : ModeledSwitch := ⟨state, model⟩
  let lines ← IO.FS.lines (root / "history.events")
  let validCount := match target with
    | .first => lines.size = 4612
    | .level2Prefix => 4612 < lines.size && lines.size ≤ 5657
    | .second => lines.size = 5658
    | .level3Prefix => 5658 < lines.size && lines.size ≤ 6822
    | .third => lines.size = 6823
  if !validCount then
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
      let _ ← IO.ofExcept (← successorStep root successor controlLine 0)
      out.putStrLn "successor control: accepted by the modeled graph checker in a discarded state"
      out.flush
      let bound := match target with
        | .second | .level3Prefix | .third => 5656
        | _ => lines.size
      for i in [4612:bound] do
        match ← successorStep root current lines[i]! (i + 1) with
        | .error reason =>
          IO.eprintln s!"blocked {i + 1}: {reason}"
          return 1
        | .ok (updated, label) =>
          current := updated
          out.putStrLn s!"event {i + 1} {label}"
          out.flush
      let result ← match target with
        | .first | .level2Prefix => pure (.ok ⟨current.val.history, current.property⟩)
        | .second | .level3Prefix | .third => do
          match ← finishSecondSwitch root current lines out with
          | .error reason => pure (.error reason)
          | .ok level3 =>
            let bound := match target with
              | .third => 6821
              | _ => lines.size
            match ← replayLevel3 root level3 lines bound out with
            | .error reason => pure (.error reason)
            | .ok final =>
              if let .third := target then finishThirdSwitch root final lines out
              else pure (.ok ⟨final.val.history, final.property⟩)
      let .ok final := result | do
        if let .error reason := result then IO.eprintln reason
        return 1
      Wire.writeStateReceipt root final.val
      summary final lines.size
      return 0

public def main (args : List String) : IO UInt32 := do
  match args with
  | [source, "--reconstructed", root] => replayReconstructed source root
  | [source, "--first-switch", root] => replaySwitch source root .first
  | [source, "--level3-prefix", root] => replaySwitch source root .level2Prefix
  | [source, "--second-switch", root] => replaySwitch source root .second
  | [source, "--level4-prefix", root] => replaySwitch source root .level3Prefix
  | [source, "--third-switch", root] => replaySwitch source root .third
  | [source, events, limit] => replayInline source events limit
  | _ => throw (IO.userError "expected verified source and staged history or mirror and count")
