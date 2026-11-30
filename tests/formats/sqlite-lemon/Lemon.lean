module
import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Input
import Silmaril.Formats.Lemon.Reader.Defs
import Silmaril.Formats.Sqlite.Grammar.Lemon.Defs

open Silmaril.Formats.Lemon
open Silmaril.Formats.Sqlite.Grammar.Lemon

private def require (test : Bool) (message : String) : IO Unit :=
  unless test do throw (IO.userError message)

private def readSource (path : System.FilePath) : IO Source := do
  IO.ofExcept (Source.read (← IO.FS.readFile path))

private def sourceFixture := r#"
%name "Mini"
%stack_size 50
%type start {struct T *}
%destructor start {destroy($$);}
%token_class pair A/B C.
%right A B.
%start_symbol start
%fallback A
  WORD
%ifdef FEATURE
  NEW
  // conditional list trivia
%else feature
  OLD
%endif feature
  .
input ::= start.
start(L) ::= A|B/C(R) pair(P). [B] { call("}", '\\'); /* { */ { more(); } }
start ::= . {NEVER-REDUCE}
start ::= .
%if LEFT && RIGHT || LAST
start ::= LEFT_ARM.
%else
%ifndef SKIP
start ::= RIGHT_ARM.
%endif
%endif
"#

private def checkFixture : IO Unit := do
  let source ← IO.ofExcept (Source.read sourceFixture)
  let active := source.activeItems []
  require (active.take 4 == [
    .directive (.setting .name (.quoted "Mini")),
    .directive (.setting .stackSize (.bare "50")),
    .directive (.type "start" (.braced "struct T *")),
    .directive (.destructor "start" (.braced "destroy($$);"))])
    "declaration argument forms"
  let rules := active.filterMap (fun | .rule r => some r | _ => none)
  require (rules == [
    ⟨⟨"input", none⟩, [⟨"start", [], none⟩], none, none⟩,
    ⟨⟨"start", some "L"⟩, [⟨"A", [(.pipe, "B"), (.slash, "C")], some "R"⟩,
      ⟨"pair", [], some "P"⟩], some "B", some (.code
        r#" call("}", '\\'); /* { */ { more(); } "#)⟩,
    ⟨⟨"start", none⟩, [], none, some .neverReduce⟩,
    ⟨⟨"start", none⟩, [], none, none⟩,
    ⟨⟨"start", none⟩, [⟨"RIGHT_ARM", [], none⟩], none, none⟩])
    "source rule order, aliases, compounds, epsilon occurrences, precedence and actions"
  let lastOnly ← IO.ofExcept (project source ["LAST", "FEATURE"])
  require (lastOnly.tables.start == "start" && lastOnly.tables.occurrences == 5)
    "explicit start and distinct occurrences"
  require (lastOnly.tables.fallback == #[("A", #["WORD", "NEW"])])
    "conditional inside a directive"
  let productions := lastOnly.tables.productions.toList
  let expandedRhs := (productions.drop 1 |>.take 9).map (·.rhs)
  let expectedRhs : List (List (Symbol)) := ["A", "B", "C"].flatMap (fun a =>
    ["A", "B", "C"].map (fun b => [Symbol.terminal a, .terminal b]))
  require (expandedRhs == expectedRhs) "ordered Cartesian expansion"
  require ((productions.drop 10 |>.take 2).map (·.rhs) == [[], []])
    "expanded duplicate epsilon rows"
  require (productions.getLast?.map (·.rhs) == some [.terminal "RIGHT_ARM"])
    "Lemon's short circuit at the first operator"
  let left ← IO.ofExcept (project source ["LEFT", "LAST"])
  require (left.tables.productions.toList.getLast?.map (·.rhs) == some [.terminal "LEFT_ARM"])
    "conditional expression and alternative arm"
  let skipped ← IO.ofExcept (project source ["SKIP"])
  require (skipped.tables.occurrences == 4 &&
    skipped.tables.fallback == #[("A", #["WORD", "OLD"])])
    "nested ifndef and fallback else"
  for malformed in [
      "%unknown {unsafe to ignore}",
      "input ::= A| B.",
      "input ::= A. { f(\"}\\\"); }",
      "%ifdef FLAG\ninput ::= .\n",
      "%endif\n",
      " %ifdef FLAG\ninput ::= .\n%endif\n",
      "%include {\n%if FLAG\n%endif\n}\ninput ::= .",
      "%if A &&\ninput ::= .\n%endif\n"] do
    require (match Source.read malformed with | .error _ => true | .ok _ => false)
      s!"expected a reader error for {repr malformed}"

/-- Check the two particular derivations against the projected rows and the
broad terminal matcher used for the comparison. -/
private def checkLookupGap : IO Unit := do
  let source ← readSource "tests/formats/sqlite-lemon/fixtures/lemon-lookup.y"
  let tables := (← IO.ofExcept (project source [])).tables
  let hasRow := fun lhs rhs => tables.productions.any (fun r => r.lhs == lhs && r.rhs == rhs)
  let matchesToken := fun (expected actual : String) =>
    expected == actual || tables.fallback.any
      (fun (target, tokens) => expected == target && tokens.contains actual) ||
    tables.wildcard == some expected
  require (hasRow tables.start [.nonterminal "stmt"]) "lookup fixture start derivation"
  for (head, actual, tail) in [("ID", "BEGIN", "Y"), ("ANY", "OTHER", "Z")] do
    require (hasRow "stmt" [.terminal head, .terminal tail] && matchesToken head actual)
      s!"broad CFG should admit the native fixture's rejected input {actual} {tail}"

private def configuredItems (source : Source) (defines : Configuration) : List Item :=
  (source.activeItems defines).map fun
    | .directive (.token tokens) => .directive (.token (select tokens))
    | .directive (.tokenClass name tokens) => .directive (.tokenClass name (select tokens))
    | .directive (.fallback target tokens) => .directive (.fallback target (select tokens))
    | .directive (.precedence assoc tokens) => .directive (.precedence assoc (select tokens))
    | item => item
where
  select {α : Type} (items : List (Guarded α)) :=
    (Guarded.selectAll defines items).map Guarded.item

private def productionRow (lhs : String) (rhs : List String) (override : Option String) : String :=
  String.intercalate " " (lhs :: rhs ++ [override.getD "-"])

/-- Interpret only Lemon's normalized `-g` format, retaining each occurrence's
ordered expansion and override separately. -/
private def reprintRows (lines : Array String) : IO (Array (List String)) := do
  let mut expanded := #[]
  for line in lines do
    if line.isEmpty || line.startsWith "//" then continue
    let [rule, marker] := line.splitOn "." | throw (IO.userError s!"invalid reprint row {line}")
    let lhs :: "::=" :: slots := rule.splitOn " " | throw (IO.userError s!"invalid reprint rule {line}")
    let override ← if marker.isEmpty then pure none else do
      let some name := (marker.dropPrefix? " [").bind (·.dropSuffix? "]") |
        throw (IO.userError s!"invalid reprint precedence {line}")
      pure (some name.toString)
    let choices := slots.map (·.splitOn "|")
    let rows := choices.foldr (fun alts suffixes => alts.flatMap (fun name =>
      suffixes.map (name :: ·))) [[]]
    expanded := expanded.push (rows.map (fun rhs => productionRow lhs rhs override))
  return expanded

private def projectionRows (projection : Projection) : Array String :=
  projection.tables.productions.map fun rule =>
    let rhs := rule.rhs.map fun | .terminal name | .nonterminal name => name
    productionRow rule.lhs rhs rule.override

/-- Lemon reprints rules in generated order. Use the native numbering probe
to put them back in source order before flattening each rule's expansions. -/
private def orderReprint (native : Array String) (reprint : Array (List String)) :
    IO (Array String) := do
  let mut bySource : Array (Option (List String)) := Array.replicate reprint.size none
  for row in native do
    unless row.startsWith "runtime-rule " do continue
    let [_, generated, source] := row.splitOn " " | throw (IO.userError s!"invalid rule identity {row}")
    let some index := source.toNat? | throw (IO.userError s!"invalid source index {source}")
    let some rows := generated.toNat?.bind (reprint[·]?) |
      throw (IO.userError s!"invalid generated index {generated}")
    require (bySource[index]? == some none) s!"invalid or duplicate source index {source}"
    bySource := bySource.set! index (some rows)
  require (bySource.all Option.isSome) "missing source rule identity"
  return (bySource.toList.flatMap (·.getD [])).toArray

private def checkMetadata (projection : Projection) (native : Array String) : IO Unit := do
  let tables := projection.tables
  let tagged := fun (tag : String) => native.filter (·.startsWith tag)
  require (tagged "start " == #[s!"start {tables.start}"]) "start symbol mismatch"
  require (tagged "wildcard " == #[s!"wildcard {tables.wildcard.getD "-"}"]) "wildcard mismatch"
  let fallback := tables.fallback.toList.flatMap fun (target, tokens) =>
    tokens.toList.map fun token => s!"fallback {token} {target}"
  require (fallback.toArray.qsort == (tagged "fallback ").qsort) "fallback mismatch"
  let priorities := tables.precedence.map fun (symbol, level, assoc) =>
    let name := match assoc with | .left => "left" | .right => "right" | .nonassoc => "nonassoc"
    s!"priority {symbol} {level} {name}"
  require (priorities.qsort == (tagged "priority ").qsort) "precedence mismatch"
  let inventory := fun tag (symbols : List String) =>
    (symbols.eraseDups.map (tag ++ ·)).toArray.qsort
  require (inventory "terminal " projection.terminals == (tagged "terminal ").qsort)
    "terminal inventory mismatch"
  let projectedNonterminals := inventory "symbol N:" projection.nonterminals
  let nativeNonterminals := tagged "symbol N:"
  require (projectedNonterminals == nativeNonterminals.qsort)
    s!"nonterminal inventory mismatch: Lean only {repr (projectedNonterminals.filter (!nativeNonterminals.contains ·))}, Lemon only {repr (nativeNonterminals.filter (!projectedNonterminals.contains ·))}"

private def compareProfile (path preprocessed reprint identities : String) (defines : Configuration)
    (occurrences rows : Nat) : IO Unit := do
  let text ← IO.FS.readFile path
  let source ← IO.ofExcept (Source.read text)
  let chunks := Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.sourceChunks
  require (String.join chunks == text) "certificate chunks differ from pinned source bytes"
  let chunked ← IO.ofExcept (Source.readChunks chunks)
  require (chunked == source) "chunked and whole-file reads differ"
  let nativePreprocessed ← readSource preprocessed
  let active := configuredItems source defines
  require (active == configuredItems nativePreprocessed []) "AST differs after native preprocessing"
  require (active.any (fun
    | .rule r => r.lhs.name == "ecmd" && r.action == some .neverReduce
    | _ => false)) "pinned NEVER-REDUCE annotation"
  let native ← IO.FS.lines identities
  let reprint ← reprintRows (← IO.FS.lines reprint)
  let nativeRows ← orderReprint native reprint
  let projected ← IO.ofExcept (project source defines)
  require (reprint.size == occurrences && projected.tables.occurrences == occurrences
    && nativeRows.size == rows && projectionRows projected == nativeRows)
    "ordered expanded productions or explicit precedence overrides differ from native reprint"
  checkMetadata projected native
  let changed ← IO.ofExcept (Source.read (text.replace "ecmd ::= SEMI." "ecmd ::= RP."))
  let changed ← IO.ofExcept (project changed defines)
  require (changed.tables.occurrences == occurrences && changed.tables.productions.size == rows
    && projectionRows changed != nativeRows) "same-size changed RHS was missed"
  IO.println s!"SQLite source: {active.length} configured AST items, {occurrences} rules, {rows} expanded productions"

public def main (args : List String) : IO Unit := do
  match args with
  | [] =>
    checkFixture
    checkLookupGap
    IO.println "Lemon AST and broad CFG fixtures passed"
  | ["default", path, preprocessed, reprint, identities] =>
    compareProfile path preprocessed reprint identities defaultConfiguration 412 463
  | ["extended", path, preprocessed, reprint, identities] =>
    compareProfile path preprocessed reprint identities extendedConfiguration 414 469
  | _ => throw (IO.userError "usage: sqlite-lemon-source [default|extended SOURCE PREPROCESSED REPRINT IDENTITIES]")
