module

import Silmaril.ProofFormats.Milawa.SixthSwitch.Defs
import Lean.Data.Json
meta import Silmaril.ProofFormats.Milawa.SixthSwitch.Defs

open Silmaril.Milawa
open Lean (Json toJson)

private def eventTag (raw : Object) : String :=
  match raw with
  | .cons (.symbol tag) (.cons (.symbol name) _) => s!"{tag} {name}"
  | _ => "malformed event"

mutual
  private def hasInduction : Appeal → Bool
    | .node (.induction _) _ _ _ => true
    | .node _ _ subproofs _ => hasInductionList subproofs

  private def hasInductionList : List Appeal → Bool
    | [] => false
    | appeal :: rest => hasInduction appeal || hasInductionList rest
end

private def inductionNote : Admission.Event → String
  | .verify event => if hasInduction event.appeal then " (induction)" else ""
  | .define event => if hasInductionList event.appeals then " (induction)" else ""
  | .skolem _ => ""

private def summary (state : Admission.State) (count : Nat) : IO Unit :=
  IO.println (s!"checked {count} sequential events, {state.context.arities.length} arities, " ++
    s!"{state.context.axioms.length} axioms and {state.context.theorems.length} theorems")

private structure Counts where
  verify : Nat := 0
  define : Nat := 0
  skolem : Nat := 0
  recursive : Nat := 0
  termination : Nat := 0

private def Counts.record (counts : Counts) : Admission.Event → Counts
  | .verify _ => { counts with verify := counts.verify + 1 }
  | .define event => { counts with
      define := counts.define + 1
      recursive := counts.recursive + (if event.appeals.isEmpty then 0 else 1)
      termination := counts.termination + event.appeals.length }
  | .skolem _ => { counts with skolem := counts.skolem + 1 }

private def objectJson : Object → Json
  | .symbol name => .arr #[.str "symbol", .str name]
  | .nat value => .arr #[.str "nat", toJson value]
  | .cons car cdr => .arr #[.str "cons", objectJson car, objectJson cdr]

private def namesJson (names : List String) : Json :=
  .arr (names.toArray.map Json.str)

mutual
  private def termJson : Term → Json
    | .var name => .arr #[.str "var", .str name]
    | .quote value => .arr #[.str "quote", objectJson value]
    | .call name args => .arr #[.str "call", .str name, .arr (argsJson args).toArray]
    | .lambdaApp formals body actuals =>
      .arr #[.str "lambda", namesJson formals, termJson body, .arr (argsJson actuals).toArray]

  private def argsJson : Arguments → List Json
    | .nil => []
    | .cons head tail => termJson head :: argsJson tail
end

private def formulaJson : Formula → Json
  | .pequal lhs rhs => .arr #[.str "pequal", termJson lhs, termJson rhs]
  | .pnot arg => .arr #[.str "pnot", formulaJson arg]
  | .por lhs rhs => .arr #[.str "por", formulaJson lhs, formulaJson rhs]

/-- Serialize the completed state by table order. This write-only receipt is hashed by
the wrapper in its temporary workspace. Replay never reads it. -/
private def writeStateReceipt (root : System.FilePath) (state : Admission.State) : IO Unit :=
  IO.FS.withFile (root / "state-receipt.jsonl") .write fun file => do
    let emit := fun (row : Array Json) => file.putStrLn (Json.arr row).compress
    let ctx := state.context
    emit #[.str "milawa-level1-state-v1", .bool ctx.baseEval, .bool ctx.induction]
    for (name, arity) in ctx.arities do
      emit #[.str "arity", .str name, toJson arity]
    for formula in ctx.axioms do
      emit #[.str "axiom", formulaJson formula]
    for formula in ctx.theorems do
      emit #[.str "theorem", formulaJson formula]
    for (name, key) in state.definitions do
      match key with
      | .reserved => emit #[.str "reserved", .str name]
      | .function formals body =>
        emit #[.str "definition", .str name, namesJson formals, objectJson body]

private def accepted (index : Nat) (raw : Object) (event : Admission.Event) : IO Unit := do
  let stdout ← IO.getStdout
  stdout.putStrLn s!"accepted {index} {eventTag raw}{inductionNote event}"
  stdout.flush

private def replay (text : String) (initial : Admission.State) (count : Nat) : IO UInt32 := do
  let chars := text.length
  let mut cursor ← IO.ofExcept (Wire.openInline text)
  let mut state := initial
  for index in [1 : count + 1] do
    let before := cursor.remaining
    let (raw, next) ← IO.ofExcept (cursor.next.mapError (s!"event {index}: " ++ ·))
    match Wire.decodeHistoryEvent raw >>= (fun event => (event.admit state).map (event, ·)) with
    | .error reason =>
      let start := chars - before.length
      let stop := chars - next.remaining.length
      IO.eprintln s!"blocked {index} [{start},{stop}) {eventTag raw}: {reason}"
      return 1
    | .ok (event, after) =>
      accepted index raw event
      state := after
      cursor := next
  if !cursor.atEnd then
    IO.eprintln "expected the end of the pinned event list"
    return 1
  summary state count
  return 0

private def readProofText (root : System.FilePath) (path : String) : IO (Except String String) := do
  if !path.startsWith "Proofs/" ||
      (path.splitOn "/").any (fun part => part.isEmpty || part == "." || part == "..") then
    return .error "invalid proof path"
  try
    return .ok (← IO.FS.readFile (root / path))
  catch error =>
    return .error s!"could not read staged proof: {error}"

private def readProof (root : System.FilePath) (path : Option String) :
    IO (Except String (Option Object)) := do
  let some path := path | return .ok none
  return (← readProofText root path) >>= fun text => (Wire.readObject text).map some

private def level2Step (root : System.FilePath) (state : FirstSwitch.State) (line : String)
    (index : Nat) : IO (Except String (Object × FirstSwitch.State)) := do
  match Wire.readStandaloneCommand line with
  | .error reason => return .error reason
  | .ok (header, path) =>
    let command : FirstSwitch.RawCommand := ⟨header, path, none⟩
    if index == 5657 && !command.isFidelity "LEVEL3.PROOFP" then
      return .error "expected the exact Level 3 fidelity formula"
    if let .error reason := Wire.checkLevel3DefinitionRecord index header path then
      return .error reason
    match path with
    | none => return (Wire.firstSwitchStep state command).map (header, ·)
    | some name =>
      return (← readProofText root name) >>= fun proof =>
        (Wire.level2DagStep state header name proof).map (header, ·)

private def readStandalone (root : System.FilePath) (line : String) :
    IO (Except String FirstSwitch.RawCommand) := do
  match Wire.readStandaloneCommand line with
  | .error reason => return .error reason
  | .ok (header, path) =>
    let proof ← readProof root path
    return proof.map fun data => ⟨header, path, data⟩

/-- Check the compact seed graph with the baseline decoder. The existing
first-switch receipt path still checks the candidate DEFINE and fidelity. -/
private def baselineDagStep (root : System.FilePath) (state : FirstSwitch.State)
    (line : String) : IO (Except String (FirstSwitch.RawCommand × FirstSwitch.State)) := do
  let parsed := Wire.readStandaloneCommand line
  let .ok (header, some path) := parsed | do
    return (← readStandalone root line) >>= fun raw =>
      (Wire.firstSwitchStep state raw).map (raw, ·)
  let raw : FirstSwitch.RawCommand := ⟨header, some path, none⟩
  if eventTag header == s!"DEFINE {FirstSwitch.candidate}" || raw.isFidelity FirstSwitch.candidate then
    return (← readStandalone root line) >>= fun full =>
      (Wire.firstSwitchStep state full).map (full, ·)
  let text ← readProofText root path
  return do
    if state.active != .predecessor then throw "expected active Level 1"
    let read := Wire.readDagWith (fun name => throw s!"nonbaseline appeal method {name}")
    match header with
    | .cons (.symbol "VERIFY") _ =>
      let some statement := raw.statement | throw "invalid VERIFY"
      let expected ← Wire.decodeFormula statement
      let (original, graph) ← read (← text) false
      let command := { raw with proof := some original }
      let ctx := state.history.context
      if !command.exactConclusion || !expected.wellFormed (Admission.arity ctx) ||
          graph.check ctx != some [expected] then
        throw "VERIFY has no checked baseline graph"
      let theorems := Admission.insertFormula expected ctx.theorems
      return (command, { state with history := { state.history with context := { ctx with theorems } } })
    | .cons (.symbol "DEFINE") _ =>
      let .define definition ← Wire.decodeStandaloneHistoryEvent header (some .nil) |
        throw "invalid source DEFINE"
      let (_, graph) ← read (← text) true
      let some claims := graph.claims | throw "invalid termination graph root"
      let next ← definition.admitWith state.history claims fun ctx => graph.check ctx == some claims
      return (raw, { state with history := next })
    | _ => throw "unexpected source proof file"

private def standaloneStep (root : System.FilePath) (line : String) (state : Admission.State) :
    IO (Except String (Object × Admission.Event × Admission.State)) := do
  let raw ← readStandalone root line
  return do
    let raw ← raw
    let event ← Wire.decodeStandaloneHistoryEvent raw.header raw.proof
    return (raw.header, event, ← event.admit state)

private def replayStandalone (root : System.FilePath) (initial : Admission.State) : IO UInt32 := do
  let lines ← IO.FS.lines (root / "history.events")
  let mut state := initial
  let mut counts : Counts := {}
  for i in [:lines.size] do
    match ← standaloneStep root lines[i]! state with
    | .error reason =>
      IO.eprintln s!"blocked {i + 1}: {reason}"
      return 1
    | .ok (header, event, after) =>
      accepted (i + 1) header event
      state := after
      counts := counts.record event
  writeStateReceipt root state
  summary state lines.size
  IO.println (s!"checked roots: {counts.verify} VERIFY, {counts.termination} termination " ++
    s!"across {counts.recursive} proof-bearing DEFINEs, {counts.define} DEFINEs and " ++
    s!"{counts.skolem} SKOLEMs total")
  IO.println s!"protected runtime entries: {state.definitions.length}"
  return 0

private def rejectControl (label : String) (result : Except String FirstSwitch.State)
    (expected : String) : IO Unit :=
  match result with
  | .error reason =>
    if reason = expected then IO.println s!"{label}: rejected ({reason})"
    else throw (IO.userError s!"{label}: unexpected rejection ({reason})")
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly accepted")

private def finishSecondSwitch (root : System.FilePath) (state : FirstSwitch.State)
    (lines : Array String) : IO (Except String SecondSwitch.Restricted) := do
  let (fidelity, path) ← IO.ofExcept (Wire.readStandaloneCommand lines[5656]!)
  let (switch, switchPath) ← IO.ofExcept (Wire.readStandaloneCommand lines[5657]!)
  let #[controlLine] ← IO.FS.lines (root / "reflexivity-control.events") |
    throw (IO.userError "expected one reflexivity control")
  let (control, controlPath) ← IO.ofExcept (Wire.readStandaloneCommand controlLine)
  let some fidelityPath := path | throw (IO.userError "missing Level 3 fidelity proof path")
  let some controlName := controlPath | throw (IO.userError "missing reflexivity control proof path")
  let fidelityText ← IO.ofExcept (← readProofText root fidelityPath)
  let controlText ← IO.ofExcept (← readProofText root controlName)
  match Wire.secondSwitchTail state ⟨fidelity, path, none⟩ ⟨switch, switchPath, none⟩
      ⟨control, controlPath, none⟩ fidelityText controlText with
  | .error reason => return .error reason
  | .ok next =>
    IO.println "omitted Level 3 fidelity VERIFY: rejected"
    IO.println "Level 2 predecessor reflexivity control: rejected"
    IO.println "accepted 5657 VERIFY INSTALL-NEW-PROOFP-LEVEL3.PROOFP"
    IO.println "accepted 5658 SWITCH LEVEL3.PROOFP (native Level 3 successor)"
    IO.println "Level 3 successor reflexivity control: accepted with a checked Level 1 witness"
    return .ok next

private def replayLevel4 (root : System.FilePath) (lines : Array String)
    (initial : SecondSwitch.Restricted) (stop : Nat) : IO (Except String SecondSwitch.Restricted) := do
  let stdout ← IO.getStdout
  let mut state := initial
  for i in [5658:stop] do
    let checked ← match Wire.readStandaloneCommand lines[i]! with
      | .error reason => pure (.error reason)
      | .ok (_, none) => pure (.error "expected a Level 4 proof path")
      | .ok (header, some path) => do
        let text ← readProofText root path
        pure do
          if i + 1 == 6822 && header != Object.application "VERIFY"
              [.symbol "INSTALL-NEW-PROOFP-LEVEL4.PROOFP", (Staged.fidelity "LEVEL4.PROOFP").toObject] then
            throw "expected the exact Level 4 fidelity VERIFY"
          return (header, ← Wire.level3DagStep state header path (← text))
    match checked with
    | .error reason => return .error s!"blocked {i + 1}: {reason}"
    | .ok (header, after) =>
      stdout.putStrLn s!"accepted {i + 1} {eventTag header}"
      stdout.flush
      state := after
  return .ok state

private def finishThirdSwitch (root : System.FilePath) (state : SecondSwitch.Restricted)
    (lines : Array String) : IO (Except String ThirdSwitch.Restricted) := do
  let (fidelity, some fidelityPath) ← IO.ofExcept (Wire.readStandaloneCommand lines[6821]!) |
    throw (IO.userError "missing Level 4 fidelity proof path")
  let (switch, switchPath) ← IO.ofExcept (Wire.readStandaloneCommand lines[6822]!)
  let #[controlLine] ← IO.FS.lines (root / "standardize-negative-control.events") |
    throw (IO.userError "expected one negative-term control")
  let (control, some controlPath) ← IO.ofExcept (Wire.readStandaloneCommand controlLine) |
    throw (IO.userError "missing negative-term control proof path")
  let definitions ← IO.ofExcept (Wire.readLevel4DefinitionPins
    (← IO.FS.lines (root / "level4-definitions.events")))
  let fidelityText ← IO.ofExcept (← readProofText root fidelityPath)
  let controlText ← IO.ofExcept (← readProofText root controlPath)
  match Wire.thirdSwitchTail state definitions ⟨fidelity, some fidelityPath, none⟩
      ⟨switch, switchPath, none⟩ ⟨control, some controlPath, none⟩ fidelityText controlText with
  | .error reason => return .error reason
  | .ok next =>
    IO.println "omitted Level 4 fidelity VERIFY: rejected"
    IO.println "accepted 6822 VERIFY INSTALL-NEW-PROOFP-LEVEL4.PROOFP"
    IO.println "Level 3 predecessor negative-term control: rejected"
    IO.println "accepted 6823 SWITCH LEVEL4.PROOFP (restricted native successor)"
    IO.println "Level 4 successor negative-term control: accepted with a checked Level 1 witness"
    return .ok next

private def replayLevel5 (root : System.FilePath) (lines : Array String)
    (initial : ThirdSwitch.Restricted) (bound : Nat) : IO (Except String ThirdSwitch.Restricted) := do
  let stdout ← IO.getStdout
  let mut state := initial
  for i in [6823:bound] do
    let checked ← match Wire.readStandaloneCommand lines[i]! with
      | .error reason => pure (.error reason)
      | .ok (_, none) => pure (.error "expected a Level 5 proof path")
      | .ok (header, some path) => do
        let text ← readProofText root path
        pure do return (header, ← Wire.level4DagStep state (i + 1) header path (← text))
    match checked with
    | .error reason => return .error s!"blocked {i + 1}: {reason}"
    | .ok (header, after) =>
      stdout.putStrLn s!"accepted {i + 1} {eventTag header}"
      stdout.flush
      state := after
  return .ok state

private def replayLevel6 (root : System.FilePath) (lines : Array String)
    (initial : FourthSwitch.Restricted) (endExclusive : Nat) :
    IO (Except String FourthSwitch.Restricted) := do
  let stdout ← IO.getStdout
  let mut state := initial
  for i in [8099:endExclusive] do
    let checked ← match Wire.readStandaloneCommand lines[i]! with
      | .error reason => pure (.error reason)
      | .ok (_, none) => pure (.error "expected a Level 6 proof path")
      | .ok (header, some path) => do
        let text ← readProofText root path
        pure do return (header, ← Wire.level5DagStep state (i + 1) header path (← text))
    match checked with
    | .error reason => return .error s!"blocked {i + 1}: {reason}"
    | .ok (header, after) =>
      stdout.putStrLn s!"accepted {i + 1} {eventTag header}"
      stdout.flush
      state := after
  return .ok state

private def readRecipeChunks (directory : System.FilePath) :
    IO (Except String (List Level6.Native.Recipes)) := do
  try
    let entries ← directory.readDir
    let mut chunks := []
    for j in [:entries.size] do
      match Wire.readLevel6RecipeChunk (← IO.FS.readFile (directory / s!"{j}.proofs")) with
      | .ok chunk => chunks := chunk :: chunks
      | .error reason => return .error s!"recipe chunk {j}: {reason}"
    return .ok chunks.reverse
  catch error =>
    return .error s!"could not read staged recipe chunks: {error}"

private def replayLevel7 (root : System.FilePath) (lines : Array String)
    (initial : FifthSwitch.Restricted) (endExclusive : Nat) :
    IO (Except String FifthSwitch.Restricted) := do
  let stdout ← IO.getStdout
  let mut state := initial
  for i in [8557:endExclusive] do
    let checked ← match Wire.readStandaloneCommand lines[i]! with
      | .error reason => pure (.error reason)
      | .ok (_, none) => pure (.error "expected a Level 7 proof path")
      | .ok (header, some path) => do
        let text ← readProofText root path
        let recipes ← readRecipeChunks (root / "Recipes" / toString (i + 1))
        pure do return (header, ← Wire.level6DagStep state (i + 1) header path (← text) (← recipes))
    match checked with
    | .error reason => return .error s!"blocked {i + 1}: {reason}"
    | .ok (header, after) =>
      stdout.putStrLn s!"accepted {i + 1} {eventTag header}"
      stdout.flush
      state := after
  return .ok state

private def finishFourthSwitch (root : System.FilePath) (prior : ThirdSwitch.Restricted)
    (lines : Array String) : IO (Except String FourthSwitch.Restricted) := do
  let (fidelity, some fidelityPath) ← IO.ofExcept (Wire.readStandaloneCommand lines[8097]!) |
    throw (IO.userError "missing Level 5 fidelity proof path")
  let (switch, switchPath) ← IO.ofExcept (Wire.readStandaloneCommand lines[8098]!)
  let #[controlLine] ← IO.FS.lines (root / "level5-control.events") |
    throw (IO.userError "expected one nullary-lambda control")
  let (control, some controlPath) ← IO.ofExcept (Wire.readStandaloneCommand controlLine) |
    throw (IO.userError "missing nullary-lambda control proof path")
  let pins ← IO.ofExcept (Wire.readLevel5DefinitionPins
    (← IO.FS.lines (root / "level5-definitions.events")))
  let fidelityText ← IO.ofExcept (← readProofText root fidelityPath)
  let controlText ← IO.ofExcept (← readProofText root controlPath)
  let result := Wire.fourthSwitchTail prior pins ⟨fidelity, some fidelityPath, none⟩
    ⟨switch, switchPath, none⟩ ⟨control, some controlPath, none⟩ fidelityText controlText
  if let .ok _ := result then
    IO.println "omitted Level 5 fidelity VERIFY: rejected"
    IO.println "accepted 8098 VERIFY INSTALL-NEW-PROOFP-LEVEL5.PROOFP"
    IO.println "Level 4 predecessor nullary-lambda control: rejected"
    IO.println "accepted 8099 SWITCH LEVEL5.PROOFP (restricted native successor)"
    IO.println "Level 5 successor nullary-lambda control: accepted with a checked Level 1 witness"
  return result

private def finishFifthSwitch (root : System.FilePath) (prior : FourthSwitch.Restricted)
    (lines : Array String) : IO (Except String FifthSwitch.Restricted) := do
  let (fidelity, some fidelityPath) ← IO.ofExcept (Wire.readStandaloneCommand lines[8555]!) |
    throw (IO.userError "expected Level 6 fidelity proof path")
  let (switch, switchPath) ← IO.ofExcept (Wire.readStandaloneCommand lines[8556]!)
  let #[controlLine] ← IO.FS.lines (root / "level6-control.events") |
    throw (IO.userError "expected one Level 6 successor control")
  let (control, some controlPath) ← IO.ofExcept (Wire.readStandaloneCommand controlLine) |
    throw (IO.userError "expected Level 6 control proof path")
  let pins ← IO.ofExcept (Wire.readLevel6DefinitionPins (← IO.FS.lines (root / "level6-definitions.events")))
  let fidelityText ← readProofText root fidelityPath
  let controlText ← readProofText root controlPath
  let result := do
    Wire.fifthSwitchTail prior pins ⟨fidelity, some fidelityPath, none⟩
      ⟨switch, switchPath, none⟩ ⟨control, some controlPath, none⟩ (← fidelityText) (← controlText)
  if result.isOk then
    IO.println "omitted Level 6 fidelity VERIFY: rejected"
    IO.println "accepted 8556 VERIFY INSTALL-NEW-PROOFP-LEVEL6.PROOFP"
    IO.println "Level 5 predecessor simple-split control: rejected"
    IO.println "accepted 8557 SWITCH LEVEL6.PROOFP (restricted native successor)"
    IO.println "Level 6 successor simple-split control: accepted with a checked Level 1 witness"
  return result

private def finishSixthSwitch (root : System.FilePath) (prior : FifthSwitch.Restricted)
    (lines : Array String) (orderedSuffix : Bool) : IO (Except String SixthSwitch.Restricted) := do
  let (fidelity, some fidelityPath) ← IO.ofExcept (Wire.readStandaloneCommand lines[9388]!) |
    throw (IO.userError "expected Level 7 fidelity proof path")
  let (switch, switchPath) ← IO.ofExcept (Wire.readStandaloneCommand lines[9389]!)
  let #[controlLine] ← IO.FS.lines (root / "level7-control.events") |
    throw (IO.userError "expected one Level 7 successor control")
  let (control, some controlPath) ← IO.ofExcept (Wire.readStandaloneCommand controlLine) |
    throw (IO.userError "expected one Level 7 control proof path")
  let pins ← IO.ofExcept (Wire.readLevel7DefinitionPins (← IO.FS.lines (root / "level7-definitions.events")))
  let fidelityText ← readProofText root fidelityPath
  let controlText ← readProofText root controlPath
  let recipes ← readRecipeChunks (root / "Recipes" / "9389")
  let start ← IO.monoMsNow
  let result := do
    Wire.sixthSwitchTail prior pins ⟨fidelity, some fidelityPath, none⟩
      ⟨switch, switchPath, none⟩ ⟨control, some controlPath, none⟩
      (← fidelityText) (← controlText) (← recipes)
  if result.isOk then
    IO.println "omitted Level 7 fidelity VERIFY: rejected"
    IO.println "accepted 9389 VERIFY INSTALL-NEW-PROOFP-LEVEL7.PROOFP"
    IO.println "Level 6 predecessor split control: rejected"
    IO.println "accepted 9390 SWITCH LEVEL7.PROOFP (restricted native successor)"
    if orderedSuffix then
      IO.println "isolated SPLIT-CONTROL: accepted with a checked Level 1 witness"
    else IO.println "accepted 9391 VERIFY SPLIT-CONTROL (isolated Level 1 witness)"
    IO.println s!"Level 7 tail: {(← IO.monoMsNow) - start} ms"
  return result

private def readSplitRecipes (directory : System.FilePath) : IO (Except String (List Level7.SplitRecipe)) := do
  try
    let entries ← directory.readDir
    let mut recipes := []
    for i in [:entries.size] do
      let text ← IO.FS.readFile (directory / s!"{i}.proof")
      match Wire.readSplitRecipe text with
      | .error reason => return .error s!"split recipe {i}: {reason}"
      | .ok recipe => recipes := recipe :: recipes
    return .ok recipes.reverse
  catch error =>
    return .error s!"could not read staged split recipes: {error}"

private def replayLevel8 (root : System.FilePath) (initial : SixthSwitch.Restricted) :
    IO (Except String SixthSwitch.Restricted) := do
  let lines ← IO.FS.lines (root / "level8-range.events")
  if lines.isEmpty || lines.size > 1238 then return .error "expected a range from original event 9391"
  let stdout ← IO.getStdout
  let mut state := initial
  for i in [:lines.size] do
    let event := i + 9391
    stdout.putStrLn s!"begin {event}"
    stdout.flush
    let checked ← match Wire.readStandaloneCommand lines[i]! with
      | .error reason => pure (.error reason)
      | .ok (_, none) => pure (.error "expected an original Level 8 proof path")
      | .ok (header, some path) => do
        let proof ← readProofText root path
        let recipes ← readSplitRecipes (root / "SplitRecipes" / toString event)
        pure (do
          let next ← Wire.level7DagStep state event header path (← proof) (← recipes)
          pure (header, next))
    match checked with
    | .error reason => return .error s!"blocked {event}: {reason}"
    | .ok (header, next) =>
      state := next
      stdout.putStrLn s!"accepted {event} {eventTag header}"
      stdout.flush
  return .ok state

private def replayFirstSwitch (root : System.FilePath) (seed : Admission.State)
    (throughLevel3 := false) (secondSwitch := false) (throughLevel4 := false)
    (thirdSwitch := false) (throughLevel5 := false) (fourthSwitch := false)
    (throughLevel6 := false) (fifthSwitch := false) (throughLevel7 := false)
    (sixthSwitch := false) (throughLevel8 := false) : IO UInt32 := do
  let sixthSwitch := sixthSwitch || throughLevel8
  let throughLevel7 := throughLevel7 || sixthSwitch
  let fifthSwitch := fifthSwitch || throughLevel7
  let throughLevel6 := throughLevel6 || fifthSwitch
  let fourthSwitch := fourthSwitch || throughLevel6
  let throughLevel5 := throughLevel5 || fourthSwitch
  let thirdSwitch := thirdSwitch || throughLevel5
  let lines ← IO.FS.lines (root / "history.events")
  let validCount :=
    if sixthSwitch then lines.size = 9390
    else if throughLevel7 then 8557 < lines.size && lines.size ≤ 9389
    else if fifthSwitch then lines.size = 8557
    else if throughLevel6 then 8099 < lines.size && lines.size ≤ 8556
    else if fourthSwitch then lines.size = 8099
    else if throughLevel5 then 6823 < lines.size && lines.size ≤ 8098
    else if thirdSwitch then lines.size = 6823
    else if throughLevel4 then 5658 < lines.size && lines.size ≤ 6822
    else if secondSwitch then lines.size = 5658
    else if throughLevel3 then 4612 < lines.size && lines.size ≤ 5657
    else lines.size = 4612
  if !validCount then
    throw (IO.userError "expected the complete first switch and the requested source prefix")
  let mut state := FirstSwitch.State.initial seed
  for i in [:4610] do
    let checked ← if sixthSwitch then baselineDagStep root state lines[i]! else do
      let raw ← readStandalone root lines[i]!
      pure (raw >>= fun command => (Wire.firstSwitchStep state command).map (command, ·))
    match checked with
    | .error reason =>
      IO.eprintln s!"blocked {i + 1}: {reason}"
      return 1
    | .ok (command, after) =>
      if after.candidateRecord.isSome && state.candidateRecord.isNone then
        IO.println s!"checked {i + 1} exact DEFINE {FirstSwitch.candidate}"
      state := after
      let stdout ← IO.getStdout
      stdout.putStrLn s!"accepted {i + 1} {eventTag command.header}"
      stdout.flush
  if !FirstSwitch.hasPinnedDelegateBodies state.history then
    IO.eprintln "blocked 4612: checker delegates differ from the pinned flag or step body"
    return 1
  let command ← IO.ofExcept (← readStandalone root lines[4611]!)
  let controlLines ← IO.FS.lines (root / "commute-or-control.events")
  let #[controlLine] := controlLines | throw (IO.userError "expected one successor control")
  let control ← IO.ofExcept (← readStandalone root controlLine)
  rejectControl "omitted fidelity VERIFY" (Wire.firstSwitchStep state command)
    "the exact fidelity formula has not been verified by the predecessor"
  rejectControl "predecessor control" (Wire.firstSwitchStep state control)
    "VERIFY proof rejected"
  let finalVerify ← readStandalone root lines[4610]!
  match finalVerify >>= fun raw => (Wire.firstSwitchStep state raw).map (raw, ·) with
  | .error reason =>
    IO.eprintln s!"blocked 4611: {reason}"
    return 1
  | .ok (verifiedRaw, verified) =>
    IO.println s!"accepted 4611 {eventTag verifiedRaw.header}"
    match Wire.firstSwitchStep verified command with
    | .error reason =>
      IO.eprintln s!"blocked 4612: {reason}"
      return 1
    | .ok successor =>
      IO.println s!"accepted 4612 {eventTag command.header}"
      let _ ← IO.ofExcept (Wire.firstSwitchStep successor control)
      IO.println "successor control: accepted with a checked Level 1 witness"
      let stdout ← IO.getStdout
      stdout.flush
      let mut current := successor
      let bound := if secondSwitch || throughLevel4 || thirdSwitch then 5656 else lines.size
      for i in [4612:bound] do
        match ← level2Step root current lines[i]! (i + 1) with
        | .error reason =>
          IO.eprintln s!"blocked {i + 1}: {reason}"
          return 1
        | .ok (header, after) =>
          stdout.putStrLn s!"accepted {i + 1} {eventTag header}"
          stdout.flush
          current := after
      let history ← if secondSwitch || throughLevel4 || thirdSwitch then do
        let installed ← finishSecondSwitch root current lines
        let .ok installed := installed | do
          if let .error reason := installed then
            IO.eprintln s!"blocked at second-switch tail (5657–5658): {reason}"
          return 1
        if throughLevel4 || thirdSwitch then
          let level4Predecessor ← replayLevel4 root lines installed (if thirdSwitch then 6821 else lines.size)
          let .ok final := level4Predecessor | do
            if let .error reason := level4Predecessor then IO.eprintln reason
            return 1
          if thirdSwitch then
            match ← finishThirdSwitch root final lines with
            | .ok successor =>
              if throughLevel5 then
                match ← replayLevel5 root lines successor (if fourthSwitch then 8097 else lines.size) with
                | .ok prior =>
                  if fourthSwitch then
                    match ← finishFourthSwitch root prior lines with
                    | .ok installed =>
                      if throughLevel6 then
                        match ← replayLevel6 root lines installed (if fifthSwitch then 8555 else lines.size) with
                        | .ok final =>
                          if fifthSwitch then
                            match ← finishFifthSwitch root final lines with
                            | .ok next =>
                              if throughLevel7 then
                                match ← replayLevel7 root lines next (if sixthSwitch then 9388 else lines.size) with
                                | .ok after =>
                                  if sixthSwitch then
                                    match ← finishSixthSwitch root after lines throughLevel8 with
                                    | .ok installed =>
                                      if throughLevel8 then
                                        match ← replayLevel8 root installed with
                                        | .ok final => pure final.history
                                        | .error reason =>
                                          IO.eprintln reason
                                          return 1
                                      else pure installed.history
                                    | .error reason =>
                                      IO.eprintln s!"blocked at sixth-switch tail (9389–9391): {reason}"
                                      return 1
                                  else pure after.history
                                | .error reason =>
                                  IO.eprintln reason
                                  return 1
                              else pure next.history
                            | .error reason =>
                              IO.eprintln s!"blocked at fifth-switch tail (8556–8557): {reason}"
                              return 1
                          else pure final.history
                        | .error reason =>
                          IO.eprintln reason
                          return 1
                      else pure installed.history
                    | .error reason =>
                      IO.eprintln s!"blocked at fourth-switch tail (8098–8099): {reason}"
                      return 1
                  else pure prior.history
                | .error reason =>
                  IO.eprintln reason
                  return 1
              else pure successor.history
            | .error reason =>
              IO.eprintln s!"blocked at third-switch tail (6822–6823): {reason}"
              return 1
          else pure final.history
        else pure installed.history
      else pure current.history
      writeStateReceipt root history
      let total ← if throughLevel8 then pure (lines.size + (← IO.FS.lines (root / "level8-range.events")).size)
        else pure lines.size
      summary history total
      return 0

private def initialState (path : System.FilePath) : IO Admission.State := do
  let seed ← IO.ofExcept (Wire.initialState (← IO.FS.readFile path))
  IO.println (s!"initial assumptions: {seed.context.axioms.length} formulas, " ++
    s!"{seed.context.arities.length} arities, {seed.definitions.length} protected runtime entries")
  return seed

public def main (args : List String) : IO UInt32 := do
  match args with
  | [source, events] => replay (← IO.FS.readFile events) (← initialState source) 100
  | [source, "--reconstructed", root] => replayStandalone root (← initialState source)
  | [source, "--first-switch", root] => replayFirstSwitch root (← initialState source)
  | [source, "--level3-prefix", root] => replayFirstSwitch root (← initialState source) true
  | [source, "--second-switch", root] => replayFirstSwitch root (← initialState source) (secondSwitch := true)
  | [source, "--level4-prefix", root] => replayFirstSwitch root (← initialState source) (throughLevel4 := true)
  | [source, "--third-switch", root] => replayFirstSwitch root (← initialState source) (thirdSwitch := true)
  | [source, "--level5-prefix", root] =>
    replayFirstSwitch root (← initialState source) (throughLevel5 := true)
  | [source, "--fourth-switch", root] =>
    replayFirstSwitch root (← initialState source) (fourthSwitch := true)
  | [source, "--level6-prefix", root] =>
    replayFirstSwitch root (← initialState source) (throughLevel6 := true)
  | [source, "--fifth-switch", root] =>
    replayFirstSwitch root (← initialState source) (fifthSwitch := true)
  | [source, "--level7-prefix", root] =>
    replayFirstSwitch root (← initialState source) (throughLevel7 := true)
  | [source, "--sixth-switch", root] =>
    replayFirstSwitch root (← initialState source) (sixthSwitch := true)
  | [source, "--level8-prefix", root] =>
    replayFirstSwitch root (← initialState source) (throughLevel8 := true)
  | _ => throw (IO.userError
      "usage: milawa-admission <verified source> <events | --reconstructed dir | --first-switch dir | --level3-prefix dir | --second-switch dir | --level4-prefix dir | --third-switch dir | --level5-prefix dir | --fourth-switch dir | --level6-prefix dir | --fifth-switch dir | --level7-prefix dir | --sixth-switch dir | --level8-prefix dir>")
