module
import Silmaril.Formats.Lemon.Reader.Defs
import Silmaril.Formats.Lemon.Table.Construction.Defs
import Silmaril.Formats.Lemon.Semantics.Execution.Agreement.Defs
import Silmaril.Formats.Lemon.Semantics.Execution.Normalize.Defs
import Lean.Data.Json.FromToJson.Basic
import Std.Data.HashMap
import LemonPush
import Silmaril.Formats.Sqlite.Sql.Transactions.Lemon.Pinned.Defs

open Silmaril.Formats.Lemon (Associativity Configuration Source)
open Silmaril.Formats.Lemon.Semantics (Agreement Policy)
open Silmaril.Formats.Lemon.Table
open Silmaril.Formats.Lemon.Table.Runtime

private def require (test : Bool) (message : String) : IO Unit :=
  unless test do throw (IO.userError message)

private def readTable (path : System.FilePath) (defines : Configuration := []) : IO Automaton := do
  let source ← IO.ofExcept (Source.read (← IO.FS.readFile path))
  IO.ofExcept (construct source defines)

private def step (table : Automaton) (state : Nat) (slot : Slot) : IO Nat := do
  let entry := table.states[state]?.bind (fun row => row.transitions.find? (fun e => e.1 == slot))
  let some (_, target) := entry | throw (IO.userError s!"missing fixture transition {repr slot}")
  return target

private def onToken (table : Automaton) (state : Nat) (token : Lookahead) : Array Action :=
  table.states[state]!.actions.filterMap fun (key, action) =>
    if key == .terminal token then some action else none

private def checkPrecedence : IO Unit := do
  let table ← readTable "tests/formats/sqlite-lemon/fixtures/lemon-precedence.y"
  require (table.unresolvedConflicts == 0) "precedence resolves all comparisons"
  require (table.grammar.fallback == [("FALL", "KEY")] && table.grammar.wildcard == some "ANY")
    "fallback and wildcard metadata"
  let x ← step table 0 (.terminal "X")
  let y ← step table 0 (.terminal "Y")
  let xz ← step table x (.terminal "Z")
  let yz ← step table y (.terminal "Z")
  require (x != y && xz == yz &&
      table.states[xz]!.items == #[(⟨⟨5⟩, 1⟩, [.token "D", .token "E"])])
    "merged kernel receives both contexts through nullable suffixes"
  let c ← step table 0 (.terminal "C")
  require (onToken table c (.token "KEY") == #[.reduce ⟨7⟩] &&
      onToken table c (.token "WORD") == #[.reduce ⟨7⟩] &&
      (onToken table c (.token "FALL")).isEmpty)
    "epsilon reduction uses FIRST of the whole token class"
  let ce ← step table c (.nonterminal "eps")
  let target ← step table ce (.multiTerminal ["KEY", "WORD"])
  require (onToken table ce (.token "KEY") == #[.shift target] &&
      onToken table ce (.token "WORD") == #[.shift target])
    "both class members share a shift target"
  let start ← step table 0 (.terminal "EXPR")
  let expr ← step table start (.nonterminal "expr")
  let plus ← step table expr (.terminal "PLUS")
  let lt ← step table expr (.terminal "LT")
  let sum ← step table plus (.nonterminal "expr")
  let cmp ← step table lt (.nonterminal "expr")
  require (onToken table sum (.token "LT") == #[.reduce ⟨8⟩])
    "HIGH override beats LT, which would beat the rule's implicit PLUS"
  require (onToken table cmp (.token "LT") == #[.error, .reduce ⟨9⟩])
    "pinned nonassoc comparison retains the reduce entry after an explicit error"
  let minus ← step table expr (.terminal "MINUS")
  let pow ← step table expr (.terminal "POW")
  let difference ← step table minus (.nonterminal "expr")
  let power ← step table pow (.nonterminal "expr")
  let powAgain ← step table power (.terminal "POW")
  require (onToken table difference (.token "MINUS") == #[.reduce ⟨11⟩] &&
      onToken table power (.token "POW") == #[.shift powAgain])
    "equal precedence reduces for left association and shifts for right association"
  let r ← step table 0 (.terminal "R")
  let rk ← step table r (.terminal "K")
  require (onToken table rk (.token "A") == #[.reduce ⟨17⟩])
    "higher precedence wins a reduce/reduce comparison even for the later rule"
  require (table.grammar.rules[18]!.precedenceToken == some "LT" &&
      table.grammar.terminals.contains "RESERVED")
    "inference scans the whole ordered compound, and declaration-only terminals are retained"

private def checkMerge : IO Unit := do
  let table ← readTable "tests/formats/sqlite-lemon/fixtures/lemon-lalr-merge.y"
  let x ← step table 0 (.terminal "X")
  let y ← step table 0 (.terminal "Y")
  let z ← step table 0 (.terminal "Z")
  let xc ← step table x (.terminal "C")
  require (xc == (← step table y (.terminal "C")) && xc == (← step table z (.terminal "C")))
    "three incoming LR(1) contexts share one LR(0) kernel"
  require (table.states[xc]!.items ==
      #[(⟨⟨7⟩, 1⟩, [.token "D", .token "E", .token "F"]),
        (⟨⟨8⟩, 1⟩, [.token "D", .token "E", .token "G"])])
    "the LALR merge creates a reduce/reduce conflict on D and E"
  require (onToken table xc (.token "D") == #[.reduce ⟨7⟩] &&
      onToken table xc (.token "E") == #[.reduce ⟨7⟩] &&
      onToken table xc (.token "G") == #[.reduce ⟨8⟩])
    "the earlier source occurrence wins tied reduce/reduce comparisons"
  let start ← step table 0 (.terminal "EXPR")
  let expr ← step table start (.nonterminal "expr")
  let plus ← step table expr (.terminal "PLUS")
  let sum ← step table plus (.nonterminal "expr")
  let again ← step table sum (.terminal "PLUS")
  require (onToken table sum (.token "PLUS") == #[.shift again] && table.unresolvedConflicts == 3)
    "an unresolved shift/reduce comparison keeps the shift"

private def checkOccurrences : IO Unit := do
  let source ← IO.ofExcept (Source.read "
input ::= A.
%ifdef FEATURE
input ::= B.
%else
input ::= C.
%endif
input ::= A.
")
  let plain ← IO.ofExcept (elaborate source [])
  let feature ← IO.ofExcept (elaborate source ["FEATURE"])
  require (plain.rules.map (·.id) == #[⟨0⟩, ⟨2⟩, ⟨3⟩] &&
      feature.rules.map (·.id) == #[⟨0⟩, ⟨1⟩, ⟨3⟩])
    "guards and duplicate rule contents preserve source occurrence identity"

private def checkRuntimeLookup : IO Unit := do
  let logical ← readTable "tests/formats/sqlite-lemon/fixtures/lemon-lookup.y"
  let nonterminals := (logical.grammar.rules.toList.map (·.lhs)).eraseDups
  let symbols := ((.terminal .eof : Key) :: logical.grammar.terminals.map (.terminal ∘ .token) ++
    nonterminals.map Key.nonterminal).toArray
  let runtime ← IO.ofExcept (normalize logical ⟨(List.range logical.states.size).toArray, symbols⟩)
  let beginState ← step logical 0 (.terminal "BEGIN")
  let idState ← step logical 0 (.multiTerminal ["ID", "STRING"])
  let anyState ← step logical 0 (.terminal "ANY")
  let decide := runtime.terminal (.state 0)
  require (decide (.token "BEGIN") == some (.shift beginState) &&
      decide (.token "OTHER") == some (.shift idState) &&
      decide (.token "UNKNOWN") == some (.shift anyState) && decide .eof == some .error)
    "packed row resolution preserves direct, fallback, wildcard and EOF priority"
  let shifted := runtime.terminal (.state beginState) (.token "X")
  require (shifted == some (.shiftReduce ⟨1⟩) &&
      (shifted.bind Decision.shiftControl?).bind (fun control => runtime.terminal control .eof) ==
        some (.reduce ⟨1⟩))
    "terminal shift-reduce consumes the token and installs a pending reduction"

private def slotName : Slot → String
  | .terminal name => s!"T:{name}"
  | .nonterminal name => s!"N:{name}"
  | .multiTerminal members => "M:" ++ String.intercalate "," members

private def tokenName : Lookahead → String
  | .eof => "$"
  | .token name => name

private def keyName : Key → String
  | .terminal token => "T:" ++ tokenName token
  | .nonterminal name => "N:" ++ name

private def assocName : Associativity → String
  | .left => "left"
  | .right => "right"
  | .nonassoc => "nonassoc"

/-- Use active source order only for interchange with Lemon's rp->index.
State names are kernels, so native DFS and Lean BFS numbering can differ. -/
private def activeIndices (table : Automaton) : Std.HashMap RuleId Nat :=
  ({} : Std.HashMap RuleId Nat).insertMany
    (table.grammar.rules.toList.zipIdx.map (fun (rule, i) => (rule.id, i)))

private def itemName (active : Std.HashMap RuleId Nat) (item : Item) : String :=
  s!"{active[item.rule]!}.{item.dot}"

private def kernelNames (table : Automaton) (active : Std.HashMap RuleId Nat) : Array String :=
  table.states.map fun state => String.intercalate "," (state.kernel.map (itemName active))

private def normalizedRows (table : Automaton) : Array String := Id.run do
  let rules := table.grammar.rules
  let active := activeIndices table
  let kernels := kernelNames table active
  let mut rows := #[s!"start {table.grammar.start}", s!"conflicts {table.unresolvedConflicts}",
    s!"wildcard {table.grammar.wildcard.getD "-"}", s!"initial {kernels[0]!}"]
  for name in table.grammar.terminals do
    rows := rows.push s!"terminal {name}"
  for (name, target) in table.grammar.fallback do
    rows := rows.push s!"fallback {name} {target}"
  for (name, priority) in table.grammar.priorities do
    rows := rows.push s!"priority {name} {priority.level} {assocName priority.associativity}"
  for rule in rules do
    let rhs := rule.rhs.toList.map slotName
    rows := rows.push (String.intercalate " "
      (["rule", toString active[rule.id]!, rule.lhs, rule.precedenceToken.getD "-"] ++ rhs))
  for h : sid in [:table.states.size] do
    let state := table.states[sid]
    let kernel := kernels[sid]!
    rows := rows.push s!"state {kernel}"
    for (slot, target) in state.transitions do
      rows := rows.push s!"goto {kernel} {slotName slot} {kernels[target]!}"
    for (item, lookaheads) in state.items do
      let name := itemName active item
      rows := rows.push s!"item {kernel} {name}"
      for token in lookaheads do
        rows := rows.push s!"lookahead {kernel} {name} {tokenName token}"
    let mut counts : Std.HashMap Key Nat := {}
    for (key, action) in state.actions do
      let ordinal := counts.getD key 0
      counts := counts.insert key (ordinal + 1)
      let value := match action with
        | .shift state => s!"shift {kernels[state]!}"
        | .reduce rule => s!"reduce {active[rule]!}"
        | .accept => "accept"
        | .error => "error"
      rows := rows.push s!"action {kernel} {keyName key} {ordinal} {value}"
  return rows

private def compareNative (label : String) (table : Automaton) (native : Array String) : IO Unit := do
  let actual := (normalizedRows table).qsort
  let expected := (native.filter (· != "")).qsort
  for i in [:max actual.size expected.size] do
    unless actual[i]? == expected[i]? do
      throw (IO.userError s!"{label}, normalized row {i + 1}:\nLean: {actual[i]?.getD "<missing>"}\nLemon: {expected[i]?.getD "<missing>"}")
  IO.println s!"{label}: {table.grammar.rules.size} rules, {table.states.size} states, {table.unresolvedConflicts} unresolved conflicts, {actual.size} matching rows"

private def symbolKey (name : String) : IO Key :=
  match name.splitOn ":" with
  | ["T", "$"] => return .terminal .eof
  | ["T", name] => return .terminal (.token name)
  | ["N", name] => return .nonterminal name
  | _ => throw (IO.userError s!"invalid C symbol {name}")

private def integers (name line : String) : IO (Array Int) := do
  let tag :: cells := line.splitOn " " | throw (IO.userError s!"missing {name}")
  require (tag == name) s!"expected {name}, found {tag}"
  cells.toArray.mapM fun cell =>
    match cell.toInt? with
    | some value => return value
    | none => throw (IO.userError s!"invalid integer {cell} in {name}")

private def naturals (name line : String) : IO (Array Nat) := do
  let values ← integers name line
  require (values.all (· ≥ 0)) s!"negative integer in {name}"
  return values.map Int.toNat

open Silmaril.Formats.Sqlite.Sql.Transactions.Lemon

private def normalizeNative (label : String) (logical : Automaton) (native : Array String) :
    IO (Tables × Array Key × Array GotoFold × Array Nat × Array RuleId) := do
  let active := activeIndices logical
  let kernels := kernelNames logical active
  let kernelId := ({} : Std.HashMap String Nat).insertMany kernels.toList.zipIdx
  let entries := fun (tag : String) =>
    (native.filter (·.startsWith (tag ++ " "))).map
      (fun line => (line.drop (tag.length + 1)).toString)
  let oldStates ← (entries "state").mapM fun kernel =>
    match kernelId[kernel]? with
    | some id => return id
    | none => throw (IO.userError s!"unknown pre-compression state {kernel}")
  let symbols ← (entries "symbol").mapM symbolKey
  let (runtime, folds) ← IO.ofExcept (normalizeWithFolds logical ⟨oldStates, symbols⟩)
  let nativeStates ← (entries "runtime-state").mapM fun kernel =>
    match kernelId[kernel]? with
    | some id => return id
    | none => throw (IO.userError s!"unknown retained state kernel {kernel}")
  require (runtime.retained == nativeStates)
    s!"{label}: resort or elision differs"
  let ruleIds := runtime.rules.toList.zipIdx.map fun (rule, i) => s!"{i} {active[rule]!}"
  require (ruleIds.toArray.qsort == (entries "runtime-rule").qsort)
    s!"{label}: runtime rule numbering differs"
  let nativeRules ← (entries "runtime-rule").mapM fun row =>
    match row.splitOn " " with
    | [number, index] =>
      match number.toNat?, index.toNat?.bind (logical.grammar.rules[·]?) with
      | some number, some rule => return (number, rule.id)
      | _, _ => throw (IO.userError s!"invalid rule numbering: {row}")
    | _ => throw (IO.userError s!"invalid native rule identity: {row}")
  return (runtime, symbols, folds, nativeStates, (nativeRules.qsort (·.1 < ·.1)).map Prod.snd)

private def emitControl (label : String) (logical : Automaton) (native : Array String)
    (path : System.FilePath) : IO Unit := do
  let (runtime, symbols, _, nativeStates, nativeRules) ← normalizeNative label logical native
  let rows ← runtime.retained.mapM fun state => do
    let some row := runtime.rows[state]?.join
      | throw (IO.userError s!"{label}: missing retained row {state}")
    let cells := row.direct.toList.zipIdx.filterMap fun (action, symbol) =>
      action.map fun value => (symbol, decisionJson value)
    return Lean.Json.mkObj [("state", Lean.toJson state), ("default", decisionJson row.default),
      ("cells", Lean.toJson cells)]
  IO.FS.writeFile path <| Lean.Json.compress <| Lean.Json.mkObj [
    ("symbols", Lean.toJson (symbols.map keyName)),
    ("nativeStates", Lean.toJson nativeStates),
    ("nativeRules", Lean.toJson (nativeRules.map RuleId.occurrence)),
    ("states", Lean.toJson runtime.retained),
    ("rules", Lean.toJson (runtime.rules.map RuleId.occurrence)),
    ("logicalStateCount", Lean.toJson runtime.rows.size),
    ("fallback", Lean.toJson runtime.fallback),
    ("wildcard", Lean.toJson runtime.wildcard),
    ("rows", Lean.toJson rows)]
where
  decisionJson : Decision → Lean.Json
    | .shift target => Lean.toJson ("shift", target)
    | .shiftReduce rule => Lean.toJson ("shiftReduce", rule.occurrence)
    | .reduce rule => Lean.toJson ("reduce", rule.occurrence)
    | .accept => Lean.toJson ("accept", 0)
    | .error => Lean.toJson ("error", 0)

private def comparePacked (label : String) (logical : Automaton)
    (native : Array String) (data : Array String) (trace : Option (Array String) := none) : IO Unit := do
  let isIdentity := fun (line : String) =>
    line.startsWith "symbol " || line.startsWith "runtime-state " || line.startsWith "runtime-rule "
  compareNative label logical (native.filter (!isIdentity ·))
  let (runtime, symbols, folds, _, _) ← normalizeNative label logical native
  let pushTable := runtime.forPush logical.grammar
  let policy ← IO.ofExcept (Policy.ofNormalized logical.grammar symbols runtime folds)
  require policy.check s!"{label}: grammar policy check failed"
  require (Agreement.check pushTable policy) s!"{label}: runtime agreement check failed"
  let expectedFolds := match label with
    | "sqlite-default" => 114
    | "sqlite-extended" => 115
    | _ => folds.size
  require (folds.size == expectedFolds) s!"{label}: unexpected number of transparent gotos"
  IO.println s!"{label}: grammar policy and runtime agreement checked on {policy.rows.length} policy rows, {policy.edges.length} edges and {folds.size} transparent gotos"
  let active := activeIndices logical
  let kernels := kernelNames logical active
  let terminalCount := logical.grammar.terminals.length + 1
  let stateCount := logical.states.size
  let ruleCount := logical.grammar.rules.size
  let retained := runtime.retained.size
  let errorCode := stateCount + ruleCount
  let firstReduce := errorCode + 3
  let bounds := #[retained, terminalCount, ruleCount, retained - 1, stateCount,
    errorCode - 1, errorCode, errorCode + 1, errorCode + 2, firstReduce,
    firstReduce + ruleCount - 1, symbols.size]
  require ((← naturals "bounds" data[0]!) == bounds) s!"{label}: C action ranges differ"
  let packed : Packed := ⟨← naturals "actions" data[1]!, ← naturals "tags" data[2]!,
    ← integers "shifts" data[3]!, ← integers "gotos" data[4]!, ← naturals "defaults" data[5]!⟩
  require (packed.shifts.size == retained && packed.defaults.size == retained &&
    packed.gotos.size ≤ retained) s!"{label}: unexpected packed row counts"
  let lhs ← naturals "rule-lhs" data[6]!
  let rhs ← integers "rule-rhs" data[7]!
  let productions := runtime.rules.map (fun rule => logical.grammar.rules[active[rule]!]!)
  require (lhs.map (fun i => symbols[i]?) ==
      productions.map (fun rule => some (.nonterminal rule.lhs)) &&
    rhs == productions.map (fun rule => -(rule.rhs.size : Int))) s!"{label}: C rule shape differs"
  let fallback ← naturals "fallback-codes" data[8]!
  let wildcard ← naturals "wildcard-code" data[9]!
  let tokenCode := fun name => runtime.codes.getD (.terminal (.token name)) 0
  let fallbackCode := fun
    | .terminal (.token name) => ((runtime.fallback.lookup name).map tokenCode).getD 0
    | _ => 0
  require (fallback == (symbols.extract 0 terminalCount).map fallbackCode &&
    wildcard == #[(runtime.wildcard.map tokenCode).getD 0]) s!"{label}: C fallback or wildcard differs"
  let decode := runtime.decode
  let mut gotoHits := 0
  let mut explicitErrors := 0
  for s in [:retained] do
    let id := runtime.retained[s]!
    let some row := runtime.rows[id]?.join | throw (IO.userError s!"{label}: missing retained row")
    require ((packed.defaults[s]?.bind decode) == some row.default)
      s!"{label}: default differs in {kernels[id]!}"
    let terminalActions ← naturals "terminal-actions" data[10 + s * 2]!
    let gotoActions ← integers "goto-actions" data[11 + s * 2]!
    require (terminalActions.size == terminalCount && gotoActions.size == symbols.size - terminalCount)
      s!"{label}: wrong exhaustive lookup dimensions"
    for h : code in [:symbols.size] do
      let key := symbols[code]
      let slot := match key with
        | .terminal _ => packed.terminalSlot s code
        | .nonterminal _ => packed.gotoSlot s code
      let expected := runtime.direct id key
      unless slot.isSome == expected.isSome && slot.bind decode == expected do
        throw (IO.userError s!"{label}: {kernels[id]!} {repr key}: direct Lean {repr expected}, C slot {repr slot} ({repr (slot.bind decode)})")
      match key with
      | .terminal input =>
        let actual := terminalActions[code]?.bind decode
        let effective := runtime.terminal (.state id) input
        unless actual == effective do
          throw (IO.userError s!"{label}: {kernels[id]!} {repr input}: effective Lean {repr effective}, C {repr actual}")
        if expected == some .error then explicitErrors := explicitErrors + 1
      | .nonterminal name =>
        let nativeCode := gotoActions[code - terminalCount]!
        let expected := runtime.goto id name
        unless (if nativeCode == -1 then expected.isNone
                else nativeCode ≥ 0 && decode nativeCode.toNat == expected && expected.isSome) do
          throw (IO.userError s!"{label}: {kernels[id]!} {name}: goto Lean {repr expected}, C code {nativeCode}")
        if expected.isSome then gotoHits := gotoHits + 1
  let pending ← naturals "pending-actions" data[10 + retained * 2]!
  require (pending == (List.range ruleCount).toArray.map (· + firstReduce) &&
    data.size == 11 + retained * 2) s!"{label}: pending reduction or output length differs"
  if label == "sqlite-default" || label == "sqlite-extended" then
    require (Pinned.agreesWith pushTable)
      s!"{label}: pinned transaction table footprint differs"
    require (Certificate.sameFeeds Pinned.table pushTable.queries Pinned.frontier)
      s!"{label}: transaction frontier reports differ from the full source-derived table"
    IO.println s!"{label}: transaction footprint and all {Pinned.frontier.length * (Token.alphabet.length + 1)} frontier pushes match"
  if let some lines := trace then
    comparePush label pushTable symbols lines
  let auto := runtime.autoReduce.filter Option.isSome
  IO.println s!"{label}: packed {retained} retained states, {stateCount - retained} elided ({auto.size} auto-reduce), {retained * terminalCount} terminal decisions, {gotoHits}/{retained * (symbols.size - terminalCount)} goto hits, {explicitErrors} explicit errors"

public def main (args : List String) : IO Unit := do
  match args with
  | [] =>
    checkPrecedence
    checkMerge
    checkOccurrences
    checkRuntimeLookup
    IO.println "Lemon logical and runtime table fixtures passed"
  | "--compare" :: label :: source :: native :: defines =>
    compareNative label (← readTable source defines) (← IO.FS.lines native)
  | "--emit-control" :: label :: source :: native :: path :: defines =>
    emitControl label (← readTable source defines) (← IO.FS.lines native) path
  | "--compare-packed" :: label :: source :: native :: packed :: defines =>
    comparePacked label (← readTable source defines) (← IO.FS.lines native) (← IO.FS.lines packed)
  | "--compare-push" :: label :: source :: native :: packed :: trace :: defines =>
    comparePacked label (← readTable source defines) (← IO.FS.lines native) (← IO.FS.lines packed)
      (some (← IO.FS.lines trace))
  | _ => throw (IO.userError
      "usage: sqlite-lemon-tables [--compare LABEL SOURCE NATIVE | --compare-packed LABEL SOURCE NATIVE PACKED | --compare-push LABEL SOURCE NATIVE PACKED TRACE | --emit-control LABEL SOURCE NATIVE OUTPUT] [MACRO ...]")
