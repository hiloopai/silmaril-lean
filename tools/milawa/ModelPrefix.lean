module

import Silmaril.Logic.Milawa.InitialTheory.Thms
import Silmaril.Logic.Milawa.Admission.Extension.Thms
import Silmaril.Logic.Milawa.Admission.Recursive.Thms
import Silmaril.Logic.Milawa.Admission.Skolem.Thms
import Silmaril.Logic.Milawa.Admission.Thms
import Silmaril.Logic.Milawa.Admission.Range.Thms
import Silmaril.Logic.Milawa.Indexed.Thms
import Silmaril.Logic.Milawa.FirstSwitch.Thms
import Silmaril.Logic.Milawa.SecondSwitch.Thms
import Silmaril.Logic.Milawa.ThirdSwitch.Thms
import Silmaril.Logic.Milawa.FourthSwitch.Thms
import Silmaril.ProofFormats.Milawa.FourthSwitch.Defs
import Silmaril.ProofFormats.Milawa.Admission.Defs
import Silmaril.ProofFormats.Milawa.Admission.Receipt.Defs
meta import Silmaril.Logic.Milawa.InitialTheory.Defs
meta import Silmaril.Logic.Milawa.Admission.Extension.Defs
meta import Silmaril.Logic.Milawa.Admission.Recursive.Defs
meta import Silmaril.Logic.Milawa.Admission.Skolem.Defs
meta import Silmaril.Logic.Milawa.Indexed.Defs
meta import Silmaril.Logic.Milawa.Admission.Range.Defs
meta import Silmaril.ProofFormats.Milawa.FourthSwitch.Defs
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

private def defineTransfer (event : DefineEvent) (before : State) (next : State)
    (admitted : ∃ proofs, { event with appeals := proofs }.admit before = .ok next) :
    Except String { _label : String // before.HasModel → next.HasModel } := do
  if present : event.equation ∈ before.context.axioms then
    have model : before.HasModel → next.HasModel := by
      intro priorModel
      obtain ⟨prior, valid⟩ := priorModel
      obtain ⟨proofs, accepted⟩ := admitted
      exact ⟨prior, DefineEvent.admit_duplicate_model (event := { event with appeals := proofs })
        valid present accepted⟩
    return ⟨"retained interpretation", model⟩
  else if nonrecursive : event.freshNonrecursive before then
    have model : before.HasModel → next.HasModel := by
      intro priorModel
      obtain ⟨prior, valid⟩ := priorModel
      obtain ⟨proofs, accepted⟩ := admitted
      let witnessed := { event with appeals := proofs }
      exact ⟨witnessed.extend prior,
        (witnessed.admit_fresh_nonrecursive valid nonrecursive accepted).2.2.2⟩
    return ⟨"extended interpretation", model⟩
  else if fresh : event.freshSignature before then
    if notPresent : Recursive.notEquation ∈ before.context.axioms then
      match compiled : Recursive.compile event with
      | .error reason => throw reason
      | .ok body =>
        have model : before.HasModel → next.HasModel := by
          intro priorModel
          obtain ⟨prior, valid⟩ := priorModel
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

private def advanceTransfer (event : Event) (before : State) (next : State)
    (accepted : event.admit before = .ok next) : Except String { _label : String // before.HasModel → next.HasModel } := do
  match kind : event with
  | .verify entry =>
    have checked : (Event.verify entry).admit before = .ok next := by simpa only [kind] using accepted
    return ⟨s!"VERIFY {entry.name}", fun model => verifyModel model checked⟩
  | .define entry =>
    let label := s!"DEFINE {entry.name}: "
    have checked : entry.admit before = .ok next := by
      simpa only [kind, Event.admit, Event.admitWith] using accepted
    have witnessed : ∃ proofs, { entry with appeals := proofs }.admit before = .ok next :=
      ⟨entry.appeals, by cases entry; exact checked⟩
    let ⟨action, model⟩ ← (defineTransfer entry before next witnessed).mapError (label ++ ·)
    return ⟨label ++ action, model⟩
  | .skolem entry =>
    let label := s!"SKOLEM {entry.name}: "
    have checked : entry.admit before = .ok next := by
      simpa only [kind, Event.admit, Event.admitWith] using accepted
    if fresh : entry.freshSignature before then
      return ⟨label ++ "constructed a proof-only witness model",
        fun model => entry.admit_hasModel model fresh checked⟩
    else throw (label ++ "signature is not fresh in the prior model")

private def advance (event : Event) (current : ModeledState) (next : State)
    (accepted : event.admit current.val = .ok next) : Except String { _label : String // next.HasModel } := do
  let ⟨label, preserves⟩ ← advanceTransfer event current.val next accepted
  return ⟨label, preserves current.property⟩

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

private def predecessorTransfer (current : FirstSwitch.State) (raw : FirstSwitch.RawCommand) :
    Except String ({ next : FirstSwitch.State // current.history.HasModel → next.history.HasModel } × String) := do
  let event ← Wire.decodeStandaloneHistoryEventWith Wire.decodeLevel2Appeal Wire.decodeAppealList raw.header raw.proof
  let ⟨next, checked⟩ ← current.admitPredecessorWith raw event admitIndexed
  let ⟨label, transfer⟩ ← advanceTransfer event current.history next.history checked
  return (⟨next, transfer⟩, label)

private def predecessorStep (current : ModeledSwitch) (raw : FirstSwitch.RawCommand) :
    Except String (ModeledSwitch × String) := do
  let (next, label) ← predecessorTransfer current.val raw
  return (⟨next.val, next.property current.property⟩, label)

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

private def graphTransfer (current : FirstSwitch.State) (command : Wire.Level2Command) :
    Except String ({ next : FirstSwitch.State // current.history.HasModel → next.history.HasModel } × String) := do
  match command with
  | .verify raw statement dag =>
    match checked : current.admitDagVerify raw statement dag with
    | .error reason => throw reason
    | .ok next => return (⟨next, fun model => graphVerifyModel model checked⟩, "checked graph")
  | .define definition dag =>
    match checked : current.admitDagDefine definition dag with
    | .error reason => throw reason
    | .ok next =>
      let ⟨label, model⟩ ← defineTransfer definition current.history
        next.history (FirstSwitch.dag_define_refines checked)
      return (⟨next, model⟩, label)

private def eventTag (header : Object) : String :=
  match header with
  | .cons (.symbol tag) (.cons (.symbol name) _) => s!"{tag} {name}"
  | _ => "malformed event"

private def successorTransfer (root : System.FilePath) (current : FirstSwitch.State) (line : String)
    (index : Nat) : IO (Except String ({ next : FirstSwitch.State // current.history.HasModel → next.history.HasModel } × String)) := do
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
        let (next, action) ← graphTransfer current (← Wire.decodeLevel2Command header file (← proof))
        return (next, s!"{eventTag header}: {action}")
    | none =>
      return do
        let event ← Wire.decodeStandaloneHistoryEvent header none
        let .skolem witness := event | throw "expected a Level 2 proof file or a SKOLEM"
        let ⟨next, checked⟩ ← FirstSwitch.admitBaseline (.skolem witness) current.history
        let ⟨label, model⟩ ← advanceTransfer (.skolem witness) current.history next checked
        return (⟨{ current with history := next }, model⟩, label)

private def successorStep (root : System.FilePath) (current : ModeledSwitch) (line : String)
    (index : Nat) : IO (Except String (ModeledSwitch × String)) := do
  let result ← successorTransfer root current.val line index
  return result.map fun (next, label) => (⟨next.val, next.property current.property⟩, label)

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

private structure CheckedEvent (initial : State) where
  range : CheckedRange initial
  label : String

private inductive GraphMode where
  | level3 | level4 | level5

private def verifyTransfer (before : State) (statement : Formula) (label : String)
    (verify : Except String State)
    (refines : ∀ next, verify = .ok next →
      ∃ appeal, (Event.verify ⟨"", statement, appeal⟩).admit before = .ok next) :
    Except String (CheckedEvent before) :=
  match verify with
  | .error reason => .error reason
  | .ok next => .ok ⟨⟨next, fun model => verifyWitnessModel model (refines next rfl)⟩, label⟩

private def graphDefineTransfer {α : Type} (before : State) (history : α → State)
    (event : DefineEvent) (label : String) (roots : Nat) (define : Except String α)
    (refines : ∀ next, define = .ok next →
      ∃ appeals, { event with appeals }.admit before = .ok (history next)) :
    Except String (CheckedEvent before) := do
  match accepted : define with
  | .error reason => throw reason
  | .ok next =>
    let ⟨action, preserves⟩ ← defineTransfer event before (history next) (refines next accepted)
    return ⟨⟨history next, preserves⟩, s!"{label}: {action} ({roots} ordered roots)"⟩

private def laterTransfer (mode : GraphMode) (root : System.FilePath) (before : State)
    (line : String) (index : Nat) : IO (Except String (CheckedEvent before)) := do
  match Wire.readStandaloneCommand line with
  | .error reason => return .error reason
  | .ok (_, none) => return .error "expected a staged graph proof path"
  | .ok (header, some path) =>
    let input ← Wire.readStagedProofText root path
    return do
      if index == 6822 && (header != ThirdSwitch.fidelityHeader || path != ThirdSwitch.fidelityPath) then
        throw "expected the exact Level 4 fidelity record"
      if index == 8098 && (header != ThirdSwitch.level5FidelityHeader || path != ThirdSwitch.level5FidelityPath) then
        throw "expected the exact Level 5 fidelity record"
      let text ← input
      let label := eventTag header
      let command ← (match mode with
        | .level3 => Wire.decodeLevel3Command
        | .level4 => Wire.decodeLevel4Command
        | .level5 => Wire.decodeLevel5Command) header path text
      match mode, command with
      | .level3, .verify raw statement proof =>
        let state : SecondSwitch.Restricted := ⟨before⟩
        verifyTransfer before statement (label ++ ": checked graph") (state.verify raw statement proof)
          (fun _ => SecondSwitch.restricted_verify_refines)
      | .level4, .verify raw statement proof =>
        let state : ThirdSwitch.Restricted := ⟨before⟩
        verifyTransfer before statement (label ++ ": checked graph") (state.verify raw statement proof)
          (fun _ => ThirdSwitch.restricted_verify_refines)
      | .level5, .verify raw statement proof =>
        let state : FourthSwitch.Restricted := ⟨before⟩
        verifyTransfer before statement (label ++ ": checked graph") (state.verify raw statement proof)
          (fun _ => FourthSwitch.restricted_verify_refines)
      | .level3, .define event proof =>
        let state : SecondSwitch.Restricted := ⟨before⟩
        graphDefineTransfer before SecondSwitch.Restricted.history event label proof.dag.roots.length
          (state.define event proof) (fun _ => SecondSwitch.restricted_define_refines)
      | .level4, .define event proof =>
        let state : ThirdSwitch.Restricted := ⟨before⟩
        graphDefineTransfer before ThirdSwitch.Restricted.history event label proof.dag.roots.length
          (state.define event proof) (fun _ => ThirdSwitch.restricted_define_refines)
      | .level5, .define event proof =>
        let state : FourthSwitch.Restricted := ⟨before⟩
        graphDefineTransfer before FourthSwitch.Restricted.history event label proof.dag.roots.length
          (state.define event proof) (fun _ => FourthSwitch.restricted_define_refines)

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

private abbrev ModeledLevel4 := { state : ThirdSwitch.Restricted // state.history.HasModel }

private abbrev RangeCheck :=
  (before : State) → (line : String) → (index : Nat) → IO (Except String (CheckedEvent before))

private def predecessorRangeCheck (root : System.FilePath) : RangeCheck := fun before line _ => do
  let raw ← Wire.readStagedCommand root line
  return do
    let (next, label) ← predecessorTransfer { history := before } (← raw)
    if next.val.candidateRecord.isSome || next.val.fidelityRecord.isSome then
      throw "checker receipt appeared inside an ordinary predecessor range"
    return ⟨⟨next.val.history, next.property⟩, label⟩

/-- A proposed entry comes only from headers. Its proof-free projection is used
to start a worker, and is compared to the checked predecessor at the join. -/
private def projectHeader (before : State) (header : Object) : Except String State := do
  match header with
  | .cons (.symbol "VERIFY") (.cons (.symbol _) (.cons claim (.symbol "NIL"))) =>
    let formula ← Wire.decodeFormula claim
    let theorems := insertFormula formula before.context.theorems
    return { before with context := { before.context with theorems } }
  | .cons (.symbol "DEFINE") _ =>
    let .define event ← Wire.decodeStandaloneHistoryEvent header (some .nil)
      | throw "expected an original DEFINE header"
    let prepared ← before.prepare event.name event.formals (.function event.formals event.rawBody)
    return { prepared with context := { prepared.context with
      axioms := insertFormula event.equation before.context.axioms } }
  | .cons (.symbol "SKOLEM") _ =>
    let .skolem event ← Wire.decodeStandaloneHistoryEvent header none | throw "expected SKOLEM"
    event.admit before
  | _ => throw "range planning requires a fixed checker and an admission record"

private structure RangePlan where
  entry : State
  first : Nat
  stop : Nat

private def planRanges (root : System.FilePath) (lines : Array String) (entry : State)
    (start stop : Nat) : IO (Array RangePlan) := do
  let mut plans := #[]
  let mut first := start
  let mut proposed := entry
  let mut cursor := entry
  let mut bytes := 0
  for i in [start:stop] do
    let (header, path) ← IO.ofExcept (Wire.readStandaloneCommand lines[i]!)
    let size ← match path with
      | none => pure 0
      | some name => do
        if !Wire.validStagedProofPath name then throw (IO.userError "invalid proof path")
        pure (← (root / name).metadata).byteSize.toNat
    if first < i && (i - first ≥ 64 || bytes + size > 8 * 1024 * 1024) then
      plans := plans.push { entry := proposed, first, stop := i }
      proposed := cursor
      first := i
      bytes := 0
    cursor ← IO.ofExcept (projectHeader cursor header)
    bytes := bytes + size
  if first < stop then plans := plans.push { entry := proposed, first, stop }
  return plans

private structure RangeResult (before : State) where
  checked : CheckedRange before
  labels : Array String
  failure : Option String := none

private def checkRange (check : RangeCheck) (lines : Array String) (plan : RangePlan) :
    IO (RangeResult plan.entry) := do
  let mut checked := CheckedRange.empty plan.entry
  let mut labels := #[]
  for i in [plan.first:plan.stop] do
    if ← IO.checkCanceled then return ⟨checked, labels, some "worker canceled"⟩
    let result ← try check checked.finish lines[i]! (i + 1) catch error => pure (.error error.toString)
    match result with
    | .error reason => return ⟨checked, labels, some reason⟩
    | .ok event =>
      checked := checked.append event.range
      labels := labels.push event.label
  return ⟨checked, labels, none⟩

private structure PendingRange where
  plan : RangePlan
  task : Task (Except IO.Error (RangeResult plan.entry))

private def replaySerial (check : RangeCheck) (lines : Array String) (before : ModeledState)
    (start stop : Nat) (out : IO.FS.Stream) : IO (Except String ModeledState) := do
  let mut current := before
  for i in [start:stop] do
    match ← check current.val lines[i]! (i + 1) with
    | .error reason => return .error s!"blocked {i + 1}: {reason}"
    | .ok event =>
      current := ⟨event.range.finish, event.range.preserves current.property⟩
      out.putStrLn s!"event {i + 1} {event.label}"
      out.flush
  return .ok current

private def replayRanges (root : System.FilePath) (check : RangeCheck) (lines : Array String)
    (before : ModeledState) (start stop : Nat) (out : IO.FS.Stream) (parallel : Bool) :
    IO (Except String ModeledState) := do
  if !parallel then return ← replaySerial check lines before start stop out
  let started ← IO.monoMsNow
  let plans ← try some <$> planRanges root lines before.val start stop catch error => do
    out.putStrLn s!"range planning failed through event {stop}: {error}. Checking the live history serially"
    out.flush
    pure none
  let some plans := plans | return ← replaySerial check lines before start stop out
  let pending ← plans.mapM fun plan => return { plan, task := ← IO.asTask (checkRange check lines plan)
    : PendingRange }
  let mut current := before
  for worker in pending do
    let plan := worker.plan
    if same : current.val = plan.entry then
      let result ← IO.ofExcept (← IO.wait worker.task)
      let updated : ModeledState := ⟨result.checked.finish,
        CheckedRange.link_hasModel same current.property result.checked⟩
      for j in [:result.labels.size] do
        out.putStrLn s!"event {plan.first + j + 1} {result.labels[j]!}"
      out.flush
      if let some reason := result.failure then
        for other in pending do IO.cancel other.task
        return .error s!"blocked {plan.first + result.labels.size + 1}: {reason}"
      current := updated
    else
      for other in pending do IO.cancel other.task
      return .error s!"blocked {plan.first + 1}: proposed range entry differs from checked ordered history"
  if !plans.isEmpty then
    let elapsed := (← IO.monoMsNow) - started
    out.putStrLn s!"joined {plans.size} checked ranges through event {stop} in {elapsed} ms by exact history equality"
    out.flush
  return .ok current

private def finishThirdSwitch (root : System.FilePath) (current : ModeledRestricted)
    (lines : Array String) (out : IO.FS.Stream) : IO (Except String ModeledLevel4) := do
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
          return .ok successor

private abbrev ModeledLevel5 := { state : FourthSwitch.Restricted // state.history.HasModel }

private def finishFourthSwitch (root : System.FilePath) (current : ModeledLevel4)
    (lines : Array String) (out : IO.FS.Stream) : IO (Except String ModeledLevel5) := do
  let pins ← IO.ofExcept (Wire.readLevel5DefinitionPins (← IO.FS.lines (root / "level5-definitions.events")))
  let (header, path) ← IO.ofExcept (Wire.readStandaloneCommand lines[8097]!)
  let switch ← IO.ofExcept (← Wire.readStagedCommand root lines[8098]!)
  let #[controlLine] ← IO.FS.lines (root / "level5-control.events")
    | throw (IO.userError "expected one nullary-lambda control")
  let (controlHeader, controlPath) ← IO.ofExcept (Wire.readStandaloneCommand controlLine)
  let some controlName := controlPath | throw (IO.userError "missing nullary-lambda control path")
  let controlText ← IO.ofExcept (← Wire.readStagedProofText root controlName)
  let (control, controlProof) ← IO.ofExcept (Wire.readNullaryLambdaControl
    ⟨controlHeader, controlPath, none⟩ controlText)
  rejectControl "omitted Level 5 fidelity VERIFY"
    (({ state := current.val } : FourthSwitch.Predecessor).install switch pins)
    "the exact Level 5 fidelity formula has not been verified by Level 4"
  let some fidelityPath := path | return .error "blocked 8098: missing Level 5 fidelity proof path"
  let input ← Wire.readStagedProofText root fidelityPath
  match input >>= fun text => Wire.readLevel4Dag text false with
  | .error reason => return .error s!"blocked 8098: {reason}"
  | .ok (raw, proof) =>
    let command : FirstSwitch.RawCommand := ⟨header, path, some raw⟩
    match accepted : FourthSwitch.verifyFidelity current.val command proof with
    | .error reason => return .error s!"blocked 8098: {reason}"
    | .ok verified =>
      have checked := ThirdSwitch.level5_fidelity_refines (FourthSwitch.verifyFidelity_refines accepted)
      let before : ModeledState := ⟨verified.state.history,
        verifyWitnessModel current.property (ThirdSwitch.restricted_verify_refines checked)⟩
      out.putStrLn s!"event 8098 {eventTag header}"
      let statement := Wire.nullaryLambdaStatement
      rejectControl "Level 4 predecessor nullary-lambda control"
        (verified.state.verify control statement controlProof) "VERIFY has no checked Level 1 witness"
      match installWithModel FourthSwitch.Restricted.history before (verified.install switch pins)
          (fun _ installed => (FourthSwitch.install_authorized installed).2.2.2.2.2) with
      | .error reason => return .error s!"blocked 8099: {reason}"
      | .ok successor =>
        out.putStrLn s!"event 8099 {eventTag switch.header}"
        match controlAccepted : successor.val.verify control statement controlProof with
        | .error reason => throw (IO.userError s!"Level 5 successor control: {reason}")
        | .ok next =>
          let _discarded : ModeledState := ⟨next, verifyWitnessModel successor.property
            (FourthSwitch.restricted_verify_refines controlAccepted)⟩
          out.putStrLn "restricted Level 5 nullary-lambda control: accepted with model preservation in a discarded state"
          out.flush
          return .ok successor

private def finishLevel6Fidelity (root : System.FilePath) (current : ModeledLevel5)
    (line : String) (out : IO.FS.Stream) : IO (Except String ModeledState) := do
  let result ← do
    match Wire.readStandaloneCommand line with
    | .error reason => pure (.error reason)
    | .ok (_, none) => pure (.error "missing Level 6 fidelity proof path")
    | .ok (header, some path) =>
      let input ← Wire.readStagedProofText root path
      pure do
        let (raw, proof) ← Wire.readLevel5Dag (← input) false
        let command : FirstSwitch.RawCommand := ⟨header, some path, some raw⟩
        verifyTransfer current.val.history FourthSwitch.level6Fidelity (eventTag header)
          (current.val.verifyLevel6Fidelity command proof) fun _ accepted =>
            FourthSwitch.restricted_verify_refines (FourthSwitch.level6_fidelity_refines accepted)
  match result with
  | .error reason => return .error s!"blocked 8556: {reason}"
  | .ok verified =>
    out.putStrLn s!"event 8556 {verified.label}"
    out.flush
    return .ok ⟨verified.range.finish, verified.range.preserves current.property⟩

private def replayLevel5 (root : System.FilePath) (lines : Array String) (initial : ModeledLevel5)
    (out : IO.FS.Stream) (parallel : Bool) : IO (Except String ModeledState) := do
  let step := laterTransfer .level5 root
  let bound := min lines.size 8555
  let mut current : ModeledState := ⟨initial.val.history, initial.property⟩
  let mut start := 8099
  -- Each large proof runs on the live state after all workers in the preceding
  -- span have joined. A later span can launch only after its isolated check.
  for index in [8305, 8308] do
    if index ≤ bound then
      let result ← replayRanges root step lines current start (index - 1) out parallel
      let .ok joined := result | return result
      out.putStrLn s!"isolated event {index}: starting after preceding ranges joined"
      out.flush
      let started ← IO.monoMsNow
      let result ← replaySerial step lines joined (index - 1) index out
      let .ok checked := result | return result
      out.putStrLn s!"isolated event {index}: checked in {(← IO.monoMsNow) - started} ms"
      out.flush
      current := checked
      start := index
  let result ← replayRanges root step lines current start bound out parallel
  let .ok joined := result | return result
  if lines.size == 8556 then
    finishLevel6Fidelity root ⟨⟨joined.val⟩, joined.property⟩ lines[8555]! out
  else return .ok joined

private inductive SwitchTarget where
  | first | level2Prefix | second | level3Prefix | third | level4Prefix | fourth | level5Prefix

private def replayAfterSecond (root : System.FilePath) (state : ModeledRestricted)
    (lines : Array String) (target : SwitchTarget) (out : IO.FS.Stream) (parallel : Bool) :
    IO (Except String ModeledState) := do
  let bound := match target with
    | .third | .level4Prefix | .fourth | .level5Prefix => 6821
    | _ => lines.size
  let step := laterTransfer .level3 root
  let before : ModeledState := ⟨state.val.history, state.property⟩
  let firstBound := min bound 5721
  let first ← replayRanges root step lines before 5658 firstBound out parallel
  let .ok throughFirst := first | return first
  let result ← if 5721 < bound then do
    checkLiteralFailure root lines[5721]!
    replayRanges root step lines throughFirst 5721 bound out parallel
  else pure (.ok throughFirst)
  let .ok final := result | return result
  match target with
  | .third | .level4Prefix | .fourth | .level5Prefix =>
    match ← finishThirdSwitch root ⟨⟨final.val⟩, final.property⟩ lines out with
    | .error reason => return .error reason
    | .ok installed =>
      let before : ModeledState := ⟨installed.val.history, installed.property⟩
      match target with
      | .third => return .ok before
      | .fourth | .level5Prefix =>
        let result ← replayRanges root (laterTransfer .level4 root) lines before 6823 8097 out parallel
        let .ok next := result | return result
        match ← finishFourthSwitch root ⟨⟨next.val⟩, next.property⟩ lines out with
        | .error reason => return .error reason
        | .ok installed =>
          match target with
          | .level5Prefix => replayLevel5 root lines installed out parallel
          | _ => return .ok ⟨installed.val.history, installed.property⟩
      | _ => replayRanges root (laterTransfer .level4 root) lines before 6823 lines.size out parallel
  | _ => return .ok final

private def replaySwitch (source root : System.FilePath) (target : SwitchTarget) (parallel := false) : IO UInt32 := do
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
    | .level4Prefix => 6823 < lines.size && lines.size ≤ 8098
    | .fourth => lines.size = 8099
    | .level5Prefix => 8099 < lines.size && lines.size ≤ 8556
  if !validCount then
    throw (IO.userError "expected the complete first switch and the requested source prefix")
  let out ← IO.getStdout
  -- Keep the actual candidate DEFINE at 4579 and its receipt in the serial tail.
  let cut := if parallel then 4578 else 0
  if parallel then
    match ← replayRanges root (predecessorRangeCheck root) lines ⟨state.history, model⟩ 0 cut out true with
    | .error reason =>
      IO.eprintln reason
      return 1
    | .ok checked => current := ⟨{ state with history := checked.val }, checked.property⟩
  for i in [cut:4610] do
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
        | .second | .level3Prefix | .third | .level4Prefix | .fourth | .level5Prefix => 5656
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
        | _ => do
          match ← finishSecondSwitch root current lines out with
          | .error reason => pure (.error reason)
          | .ok level3 => replayAfterSecond root level3 lines target out parallel
      let .ok final := result | do
        if let .error reason := result then IO.eprintln reason
        return 1
      Wire.writeStateReceipt root final.val
      summary final lines.size
      return 0

private def switchTarget : String → Option SwitchTarget
  | "--first-switch" => some .first
  | "--level3-prefix" => some .level2Prefix
  | "--second-switch" => some .second
  | "--level4-prefix" => some .level3Prefix
  | "--third-switch" => some .third
  | "--level5-prefix" => some .level4Prefix
  | "--fourth-switch" => some .fourth
  | "--level6-prefix" => some .level5Prefix
  | _ => none

public def main (args : List String) : IO UInt32 := do
  match args with
  | [source, "--reconstructed", root] => replayReconstructed source root
  | [source, mode, root, "--ranges"] =>
    let some target := switchTarget mode | throw (IO.userError "expected a switch replay mode")
    replaySwitch source root target true
  | [source, mode, root] =>
    if let some target := switchTarget mode then replaySwitch source root target
    else replayInline source mode root
  | _ => throw (IO.userError "expected verified source and staged history or mirror and count")
