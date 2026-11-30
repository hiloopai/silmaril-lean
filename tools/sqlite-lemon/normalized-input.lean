module
public meta import Silmaril.Formats.Lemon.Table.Construction.Defs
public meta import Silmaril.Formats.Lemon.Table.Runtime.Normalize.Defs
public meta import Silmaril.Formats.Lemon.Semantics.Execution.Normalize.Defs
public meta import Silmaril.Formats.Lemon.Semantics.Execution.Replay.Defs
public meta import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Native

open Silmaril.Formats.Lemon.Table
open Silmaril.Formats.Lemon.Table.Runtime (Numbering Tables GotoFold normalizeWithFolds)
open Silmaril.Formats.Lemon.Semantics (Policy)
open Silmaril.Formats.Lemon.Table.Runtime (PushControl Decision)
open Silmaril.Formats.Lemon.Semantics.Replay (controlIndex Input)
open Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned (defaultGrammar extendedGrammar)

meta def readProfile (grammar : Grammar) (nativePath : String) :
    IO (Automaton × Numbering) := do
  let logical ← IO.ofExcept (constructFromGrammar grammar)
  let active := ({} : Std.HashMap RuleId Nat).insertMany
    (logical.grammar.rules.toList.zipIdx.map fun (rule, i) => (rule.id, i))
  let kernelIds := ({} : Std.HashMap String Nat).insertMany
    (logical.states.toList.zipIdx.map fun (state, id) =>
      (String.intercalate "," (state.kernel.map (fun item => s!"{active[item.rule]!}.{item.dot}")), id))
  let lines ← IO.FS.lines nativePath
  let entries := fun (tag : String) =>
    (lines.filter (·.startsWith (tag ++ " "))).map (fun line => (line.drop (tag.length + 1)).toString)
  let states := (entries "state").map (fun kernel => kernelIds[kernel]!)
  let symbols ← (entries "symbol").mapM fun cell =>
    if cell == "T:$" then pure (.terminal .eof)
    else if cell.startsWith "T:" then pure (.terminal (.token (cell.drop 2).toString))
    else if cell.startsWith "N:" then pure (.nonterminal (cell.drop 2).toString)
    else throw (IO.userError s!"bad symbol {cell}")
  return (logical, ⟨states, symbols⟩)

meta def textLook : Lookahead → String
  | .eof => ".eof"
  | .token name => s!".token {repr name}"

meta def textKey : Key → String
  | .terminal look => s!".terminal ({textLook look})"
  | .nonterminal name => s!".nonterminal {repr name}"

meta def textControl : PushControl → String
  | .lookup (.state n) => s!".lookup (.state {n})"
  | .lookup (.pending id) => s!".lookup (.pending ⟨{id.occurrence}⟩)"
  | .accept => ".accept"
  | .invalid => ".invalid"

meta def textDecision : Decision → String
  | .shift state => s!".shift {state}"
  | .shiftReduce id => s!".shiftReduce ⟨{id.occurrence}⟩"
  | .reduce id => s!".reduce ⟨{id.occurrence}⟩"
  | .accept => ".accept"
  | .error => ".error"

meta def textList (items : List String) : String :=
  "[" ++ String.intercalate ", " items ++ "]"

meta def rows (table : Tables) (keys : Array Key) : Array String :=
  table.rows.mapIdx fun id row =>
    match row with
    | none => "none"
    | some row =>
      let entries := keys.toList.filterMap fun key =>
        (table.direct id key).map (key, ·)
      let direct := entries.filterMap fun (key, cell) =>
        match key with
        | .terminal look => some s!"({textLook look}, {textDecision cell})"
        | _ => none
      let gotos := entries.filterMap fun (key, cell) =>
        match key with
        | .nonterminal name => some s!"({repr name}, {textDecision cell})"
        | _ => none
      s!"some ⟨{textList direct}, {textDecision row.default}, {textList gotos}⟩"

meta def writeBlocks (out : IO.FS.Handle) (stem type : String) (items : Array String) :
    IO (Array String) := do
  let mut names := #[]
  for start in [:((items.size + 31) / 32)] do
    let name := stem ++ toString start
    let part := items.extract (start * 32) ((start + 1) * 32)
    out.putStrLn s!"private def {name} : Array ({type}) := #["
    for item in part do out.putStrLn ("  " ++ item ++ ",")
    out.putStrLn "]"
    out.putStrLn ""
    names := names.push name
  return names

meta def writeProfile (name : String) (grammar : Grammar) (logicalPath output : String) : IO Unit := do
  let (logical, numbering) ← readProfile grammar logicalPath
  let (table, folds) ← IO.ofExcept (normalizeWithFolds logical numbering)
  let policy ← IO.ofExcept (Policy.ofNormalized grammar numbering.symbols table folds)
  let limit := max (2 * table.rows.size + 2)
    ((grammar.rules.foldl (fun maxId prod => max maxId prod.id.occurrence) 0) * 2 + 4)
  let mut reverseEdges : Array (List String) := Array.replicate limit []
  for (source, key, target) in policy.edges do
    let idx := controlIndex target
    reverseEdges := reverseEdges.modify idx (s!"({textControl source}, {textKey key})" :: ·)
  let out ← IO.FS.Handle.mk output .write
  out.putStrLn "module"
  out.putStrLn "public import Silmaril.Formats.Lemon.Semantics.Execution.Replay.Defs"
  out.putStrLn ""
  out.putStrLn "/-! Generated normalized decision data. See tools/sqlite-lemon/normalized-input.lean. -/"
  out.putStrLn "namespace Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized"
  out.putStrLn ""
  out.putStrLn "open Silmaril.Formats.Lemon.Table (Key)"
  out.putStrLn "open Silmaril.Formats.Lemon.Table.Runtime (PushControl)"
  out.putStrLn "open Silmaril.Formats.Lemon.Semantics.Replay (Input StateRow)"
  out.putStrLn ""
  out.putStrLn "set_option maxRecDepth 10000"
  out.putStrLn "set_option maxHeartbeats 5000000"
  out.putStrLn ""
  let stateBlocks ← writeBlocks out "states" "Option StateRow" (rows table numbering.symbols)
  let incomingBlocks ← writeBlocks out "incoming" "List (PushControl × Key)"
    (reverseEdges.map (textList ∘ List.reverse))
  out.putStrLn "public def"
  out.putStrLn s!"    {name}Input : Input where"
  out.putStrLn s!"  limit := {limit}"
  out.putStrLn ("  states := #" ++ textList stateBlocks.toList)
  out.putStrLn ("  incoming := #" ++ textList incomingBlocks.toList)
  out.putStrLn "  folds := ["
  for fold in folds do
    let steps := fold.steps.map (fun step => s!"⟨⟨{step.rule.occurrence}⟩, {repr step.lhs}⟩")
    out.putStrLn s!"    ((.lookup (.state {fold.state}), {repr fold.rhs}), {textList steps}),"
  out.putStrLn "  ]"
  out.putStrLn ""
  out.putStrLn "end Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized"

public meta def main (args : List String) : IO Unit := do
  match args with
  | ["default", witness, output] => writeProfile "default" defaultGrammar witness output
  | ["extended", witness, output] => writeProfile "extended" extendedGrammar witness output
  | _ => throw (IO.userError "usage: normalized-input.lean (default|extended) LOGICAL-EXPORT OUTPUT")
