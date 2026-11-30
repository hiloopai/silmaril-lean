module
public import Silmaril.Formats.Lemon.Table.Runtime.Push.Defs
import Silmaril.Formats.Lemon.Runtime.Execution.Sequence.Defs
import Silmaril.Formats.Sqlite.Sql.Transactions.Lemon.Defs

open Silmaril.Formats.Lemon.Table
open Silmaril.Formats.Lemon.Table.Runtime
open Silmaril.Formats.Sqlite.Sql.Transactions.Lemon (TransactionStatement TransactionValue transactionReduction)
open Silmaril.Formats.Lemon.Runtime (Entry Event Halt Hooks Input Parser Report TokenCall runComplete runPush)

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def nat (field text : String) : IO Nat :=
  match text.toNat? with
  | some n => pure n
  | none => throw (IO.userError s!"invalid {field}: {text}")

private structure Value where
  text : String := ""
  transaction : TransactionValue := .other

private abbrev TestParser := Parser Nat Nat PushControl Key Value
private abbrev TestReport := Report TestParser (List TransactionStatement) Key RuleId String

private def majorCode (table : Tables) (input : Input Key String) : Nat :=
  match input with
  | .eof _ => 0
  | .token key _ => table.codes.getD key 0

private def inputPayload : Input Key String → String
  | .eof payload | .token _ payload => payload

private def fixtureDestroy (table : Tables) (entry : Entry PushControl Key Value) : List String :=
  match entry.major with
  | .terminal (.token _) => [s!"destroy {table.codes.getD entry.major 0}:{entry.minor.text}"]
  | _ => []

/-- The fixture's explicit alias effects and token cleanup have observable values.
For SQLite the observation is structural and the optional AST algebra is independent. -/
private def hooks (table : PushTable) (fixture : Bool) :
    Hooks Nat Nat PushControl Key RuleId String Value (List TransactionStatement) String where
  reduce context extra id stack input world :=
    match table.productions[id]? with
    | none => ({}, world, [])
    | some production =>
      if fixture then
        let rhs := stack.reverse
        let (observations, unaliased) :=
          match production.rhs.toList, rhs with
          | [.multiTerminal _, .terminal "Y"], entry :: rest
          | [.terminal "ANY", .terminal "Z"], entry :: rest =>
            ([s!"alias {context}:{extra}:{table.tables.codes.getD entry.major 0}:{entry.minor.text}:{majorCode table.tables input}:{inputPayload input}"],
              rest)
          | _, _ => ([], rhs)
        ({}, world, observations ++ unaliased.flatMap (fixtureDestroy table.tables))
      else
        let value := transactionReduction production (stack.map (·.minor.transaction))
        let world := match value with
          | .statement statement => statement :: world
          | _ => world
        (⟨"", value⟩, world, [])
  accept _ _ world := (world, [])
  syntaxError c a input world :=
    (world, if fixture then [s!"error {c}:{a}:{majorCode table.tables input}:{inputPayload input}"] else [])
  discardInput _ _ input world :=
    (world, if fixture && majorCode table.tables input != 0 then
      [s!"destroy {majorCode table.tables input}:{inputPayload input}"] else [])
  overflow c a world := (world, if fixture then [s!"overflow {c}:{a}"] else [])
  discard _ _ entry world := (world, if fixture then fixtureDestroy table.tables entry else [])

private def numericIndex {α : Type} [BEq α] (items : Array α) (value : α) : IO Nat :=
  match items.findIdx? (· == value) with
  | some i => pure i
  | none => throw (IO.userError "trace refers to an unmapped state or rule")

private def controlCode (table : Tables) : PushControl → IO Nat
  | .lookup (.state state) => numericIndex table.retained state
  | .lookup (.pending rule) => return table.rows.size + table.rules.size + 3 + (← numericIndex table.rules rule)
  | .accept => pure (table.rows.size + table.rules.size + 1)
  | .invalid => throw (IO.userError "invalid control in trace")

private def eventLine (table : Tables) (input : Input Key String) : Event Key RuleId String → IO String
  | .shift key => pure s!"shift {table.codes.getD key 0}"
  | .reduce rule => return s!"reduce {← numericIndex table.rules rule} {majorCode table input} {inputPayload input}"
  | .accept => pure "accept"
  | .syntaxError => pure "syntax-error"
  | .discardInput => pure "discard-input"
  | .overflow => pure "overflow"
  | .discard key => pure s!"discard {table.codes.getD key 0}"
  | .effect value => pure s!"effect {value}"

private def reportLines (table : Tables) (input : Input Key String) (report : TestReport) : IO (List String) := do
  let events ← report.events.mapM (eventLine table input)
  let cells ← report.state.stack.mapM fun entry =>
    return s!" {table.codes.getD entry.major 0}:{← controlCode table entry.control}"
  return events ++ ["end" ++ String.join cells]

private def checkOverflowOrder (table : Tables) (name : String) (lines : List String) : IO Unit := do
  let first ← match name with
    | "shift-overflow" => pure 30
    | "epsilon-overflow" => pure 40
    | _ => throw (IO.userError s!"unexpected fixture overflow in {name}")
  let pop := fun (token : String) (minor : Nat) =>
    let major := table.codes.getD (.terminal (.token token)) 0
    [s!"discard {major}", s!"effect destroy {major}:{minor}"]
  let expected := pop "OPEN" (first + 2) ++ pop "OPEN" (first + 1) ++ pop "NEST" first ++
    ["overflow", s!"effect overflow 71:{first + 203}", "end"]
  require (lines == expected) s!"{name}: expected top-first destruction before the overflow callback"

private def checkFixtureStreams (table : PushTable) : IO Unit := do
  let machine := table.machine fun (payload : String) => { text := payload : Value }
  let run := fun (fuel : Nat) (tokens : List (String × Nat)) (eof : Nat) =>
    let calls := tokens.map fun (name, minor) =>
      (⟨.terminal (.token name), toString minor, 200 + minor⟩ : TokenCall Key String Nat)
    runComplete machine (hooks table true) 4 fuel (toString eof) (200 + eof) calls (Parser.init 71) []
  let pending := [("GOTO", 18), ("Q", 19), ("END", 20)]
  let complete := run 100 pending 21
  require (complete.calls.map (·.halt) == [.shifted, .shifted, .shifted, .accepted] &&
    complete.summary.halt == .accepted && complete.summary.state.lastExtra == some 221)
    "pending goto stream must accept on its explicit EOF call"
  let short := run 1 (pending ++ [("BEGIN", 99)]) 21
  require (short.calls.map (·.halt) == [.shifted, .shifted, .exhausted] &&
    short.summary.halt == .exhausted && short.summary.state.lastExtra == some 220 &&
    (short.summary.events.countP fun | .reduce _ => true | _ => false) == 1)
    "exhaustion must retain the committed reduction and stop before the next token or EOF"
  let bad := run 100 [("BEGIN", 10), ("BAD", 11), ("X", 12), ("END", 13)] 14
  require (bad.calls.map (·.halt) == [.shifted, .rejected] && bad.summary.halt == .rejected &&
    bad.summary.state.lastExtra == some 211)
    "a rejected token must stop the stream"
  for (first, lastToken) in [(30, "OPEN"), (40, "CLOSE")] do
    let full := run 100
      [("NEST", first), ("OPEN", first + 1), ("OPEN", first + 2), (lastToken, first + 3), ("BEGIN", 99)] 100
    require (full.calls.map (·.halt) == [.shifted, .shifted, .shifted, .overflow] &&
      full.summary.halt == .overflow && full.summary.state.lastExtra == some (first + 203))
      "shift and empty-rule overflow must finish without a later call"

private def checkSQLiteEnd (extended : Bool) (label : String) (halt : Halt) (complete : Nat → TestReport) : IO Unit := do
  match label with
  | "empty-accept" => require (halt == .accepted) "native empty statement must accept"
  | "begin" | "savepoint-fallback" | "rollback-to" | "release" | "end" | "commit-outside" =>
    require (halt == .shifted) s!"{label}: driver should finish after the semicolon"
    let eof := complete 100
    require (eof.halt == .accepted && eof.state.stack.isEmpty)
      s!"{label}: Lean parser should accept with an explicit EOF"
    if label == "begin" then
      match eof.world with
      | [.begin .immediate] => pure ()
      | _ => throw (IO.userError "transaction projection should produce BEGIN IMMEDIATE")
    if label == "commit-outside" then
      match eof.world with
      | [.commit] => pure ()
      | _ => throw (IO.userError "transaction projection should produce COMMIT")
  | "begin-near-miss" | "rollback-near-miss" | "release-incomplete" =>
    require (halt == .rejected) s!"{label}: expected a parser-level syntax error"
  | "delete-limit" | "ordered-set" =>
    require (halt == (if extended then .shifted else .rejected))
      s!"{label}: expected a semantic error in extended SQLite and syntax error in default SQLite"
  | _ => throw (IO.userError s!"unknown SQLite push case {label}")

/-- Replay the actual native input stream, comparing every observable event
and the resulting stack in the native numbering on each push. -/
public def comparePush (label : String) (table : PushTable) (symbols : Array Key)
    (lines : Array String) : IO Unit := do
  let fixture := label == "push-fixture"
  let extended := label == "sqlite-extended"
  let machine := table.machine fun (payload : String) => { text := payload : Value }
  let handler := hooks table fixture
  require (table.tables.retained.all fun id =>
    ((table.tables.terminal (.state id) .eof).bind Decision.shiftControl?).isNone)
    s!"{label}: the push profile excludes shifts of EOF"
  let mut parser : TestParser := Parser.init 71
  let mut world : List TransactionStatement := []
  let mut pending : List String := []
  let mut capacity := 0
  let mut caseName := ""
  let mut halt := Halt.invalid
  let mut cases := 0
  let mut pushes := 0
  let mut reductions := 0
  let mut maxReductions := 0
  let mut gotoPending := 0
  let mut rejects := 0
  let mut accepts := 0
  let mut overflows := 0
  let mut drivers := 0
  for line in lines do
    match line.splitOn " " with
    | ["case", name, depth] =>
      require pending.isEmpty s!"{label}: missing push trace before {name}"
      capacity ← nat "capacity" depth
      parser := Parser.init 71
      world := []
      halt := .invalid
      caseName := name
      cases := cases + 1
    | ["push", major, payload] =>
      require (cases > 0 && pending.isEmpty) s!"{label}: missing case or push trace in {caseName}"
      let code ← nat "major" major
      let input : Input Key String ← if code == 0 then pure (.eof payload) else
        match symbols[code]? with
        | some (.terminal (.token name)) => pure (terminalInput name payload)
        | _ => throw (IO.userError s!"{label}: nonterminal input {major}")
      let extra ← if fixture then
        pure (200 + (← nat "fixture payload" payload))
      else pure 0
      let result := runPush machine handler capacity 100 input extra parser world
      require (result.halt != .invalid && result.halt != .exhausted)
        s!"{label}/{caseName}: {repr result.halt} on {major} {payload}"
      let reduceCount := result.events.countP (fun | .reduce _ => true | _ => false)
      if fixture && caseName == "goto-pending" && reduceCount == 2 && code != 0 then
        let short := runPush machine handler capacity 1 input extra parser world
        require (short.halt == .exhausted &&
          (short.events.countP fun | .reduce _ => true | _ => false) == 1)
          "bounded execution must report exhaustion after the committed reduction"
      if fixture && caseName == "reuse-and-direct" && payload == "13" then
        require (result.halt == .shifted && reduceCount == 1)
          "optimized unary goto should skip its redundant reduction"
      pending ← reportLines table.tables input result
      if fixture && result.halt == .overflow then
        checkOverflowOrder table.tables caseName pending
      parser := result.state
      world := result.world
      halt := result.halt
      pushes := pushes + 1
      reductions := reductions + reduceCount
      maxReductions := max maxReductions reduceCount
      if halt == .accepted then accepts := accepts + 1
      if halt == .rejected then rejects := rejects + 1
      if halt == .overflow then overflows := overflows + 1
    | ["driver", _, _] =>
      require pending.isEmpty s!"{label}: truncated push before driver result"
      checkSQLiteEnd extended caseName halt (fun fuel => runPush machine handler capacity fuel (.eof "-") 0 parser world)
      drivers := drivers + 1
    | ["goto-pending"] =>
      require (pending.head?.any (·.startsWith "reduce ")) s!"{label}: goto should reduce on the same push"
      gotoPending := gotoPending + 1
    | _ =>
      let expected :: rest := pending | throw (IO.userError s!"{label}/{caseName}: unexpected C line {line}")
      require (line == expected) s!"{label}/{caseName}, push {pushes}: Lean {expected}, C {line}"
      pending := rest
  require pending.isEmpty s!"{label}: truncated final push"
  require (pushes > 0 && maxReductions > 1 && gotoPending > 0 && rejects > 0 && accepts > 0)
    s!"{label}: missing push coverage"
  if fixture then
    require (cases == 6 && overflows == 2 && accepts == 4 && rejects == 2 && drivers == 0)
      "fixture must exercise acceptance/reuse, errors, and both overflow sites"
    checkFixtureStreams table
  else
    for (tokens, expected) in [
        (["BEGIN", "SEMI"], TransactionStatement.begin .deferred),
        (["BEGIN", "DEFERRED", "SEMI"], .begin .deferred),
        (["BEGIN", "EXCLUSIVE", "TRANSACTION", "SEMI"], .begin .exclusive),
        (["END", "SEMI"], .commit), (["ROLLBACK", "TRANSACTION", "SEMI"], .rollback)] do
      let mut projectedParser : TestParser := Parser.init 71
      let mut statements := []
      for token in tokens do
        let result := runPush machine handler 50 100 (terminalInput token token) 0 projectedParser statements
        require (result.halt == .shifted) s!"{label}: expected shift in {repr tokens}"
        projectedParser := result.state
        statements := result.world
      let result := runPush machine handler 50 100 (.eof "-") 0 projectedParser statements
      require (result.halt == .accepted && result.world == [expected])
        s!"{label}: transaction projection differs for {repr tokens}"
    require (cases == 12 && cases == drivers &&
      accepts == 1 && rejects == (if extended then 3 else 5) && overflows == 0) s!"{label}: missing SQLite push cases"
  IO.println s!"{label}: {cases} cases, {pushes} pushes and stack snapshots, {reductions} reductions (max {maxReductions} per push), {gotoPending} pending gotos, {accepts} accepts, {rejects} syntax errors, {overflows} overflows"
