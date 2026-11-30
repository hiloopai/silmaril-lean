module
public meta import Silmaril.Formats.Lemon.Table.Construction.Defs
public meta import Silmaril.Formats.Lemon.Table.Runtime.Normalize.Certificate.Discovery.Defs
public meta import Silmaril.Formats.Lemon.Table.Runtime.Normalize.Certificate.Resort.Defs
public meta import Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted.Defs
public meta import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Actions.Default
public meta import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Actions.Extended
public meta import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Construction.Default
public meta import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Construction.Extended

open Silmaril.Formats.Lemon.Table
open Silmaril.Formats.Lemon.Table.Construction (Witness Dotted)
open Silmaril.Formats.Lemon.Table.Construction.Actions (ActionWitness)
open Silmaril.Formats.Lemon.Table.Runtime.Normalization
open Silmaril.Formats.Lemon.Table.Runtime.Normalization.Discovery
open Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted (Profile)
open Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Construction

meta def kernelText : List Dotted → String :=
  String.intercalate "," ∘ List.map (fun item => s!"{item.rule}.{item.dot}")

meta def permutation (label : String) (positions : Array Nat) : IO StateOrder := do
  let mut ranks := Array.replicate positions.size positions.size
  for (value, rank) in positions.toList.zipIdx do
    unless ranks[value]? == some positions.size do
      throw (IO.userError s!"invalid {label} index {value}")
    ranks := ranks.set! value rank
  let order : StateOrder := ⟨positions, ranks⟩
  unless order.check positions.size do
    throw (IO.userError s!"invalid {label} permutation")
  return order

meta def cursorText (cursor : Cursor) : String :=
  "⟨" ++ toString cursor.next ++ ", " ++ reprStr cursor.pending ++ "⟩"

meta def writeDiscovery (label outputPath : String) (grammar : Grammar) (lr : Witness)
    (order original : StateOrder) :
    IO Unit := do
  let mut cursor := start lr
  let mut trace : Array Cursor := #[cursor]
  let mut counts : Array Nat := #[]
  let mut steps := 0
  let mut bound := 1
  for index in [:lr.rowCount] do
    let some row := lr.rowAt index | throw (IO.userError s!"missing LR row {index}")
    bound := bound + row.edges.length
  for i in [:bound] do
    let some next := step grammar lr order original cursor |
      throw (IO.userError s!"{label}: discovery differs after step {i}, cursor {repr cursor}")
    cursor := next
    steps := steps + 1
    if i % 128 == 127 || cursor.pending.isEmpty then
      trace := trace.push cursor
      counts := counts.push steps
      steps := 0
    if cursor.pending.isEmpty then break
  unless cursor.next == lr.rowCount && cursor.pending.isEmpty do
    throw (IO.userError "incomplete DFS")
  IO.println s!"{label}: source LR discovery matched all {cursor.next} positions in {counts.sum} steps"
  let format := "Silmaril.Formats.Sqlite.Grammar.Lemon"
  let ns := s!"Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.{label}"
  let dataNs := s!"{format}.Normalized.Logical.{label}.DiscoveryData"
  let witnessName := label.toLower ++ "Witness"
  let args := s!"profile.grammar {witnessName} order original"
  let mut data := s!"module\npublic import {format}.Pinned.Construction.{label}\n" ++
    "public import Silmaril.Formats.Lemon.Table.Runtime.Normalize.Certificate.Discovery.Defs\n\n" ++
    "/-! Intermediate cursors for the checked LR state discovery run. -/\n\n" ++
    s!"namespace {dataNs}\n\n" ++
    "open Silmaril.Formats.Lemon.Table.Runtime.Normalization.Discovery\n" ++
    s!"open {format}.Pinned.Construction\n\n@[expose] public section\n\n"
  data := data ++ s!"def cursor0 : Cursor := start {witnessName}\n\n"
  for index in [1:trace.size - 1] do
    data := data ++ s!"def cursor{index} : Cursor := {cursorText (trace[index]?.getD (start lr))}\n\n"
  data := data ++ s!"def cursor{trace.size - 1} : Cursor := finish {witnessName}\n\nend\n\nend {dataNs}\n"
  IO.FS.writeFile (outputPath ++ "/DiscoveryData.lean") data
  let imports := s!"public import {dataNs}\npublic import {format}.Normalized.Logical.{label}\n" ++
    s!"public import {format}.Pinned.Construction.{label}\n" ++
    "public import Silmaril.Formats.Lemon.Table.Runtime.Normalize.Certificate.Discovery.Thms\n" ++
    "meta import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Reduction\n\n"
  let header := s!"namespace {ns}\n\n" ++
    "open Silmaril.Formats.Lemon.Table.Runtime.Normalization.Discovery\n" ++
    s!"open {format}.Normalized.Logical.{label}\nopen {dataNs}\n" ++
    s!"open {format}.Emitted\nopen {format}.Pinned.Construction\n" ++
    "open Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized\n\n" ++
    "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option Elab.async false\n\n"
  let mut shards := ""
  for begin in List.range' 0 ((counts.size + 7) / 8) 8 do
    shards := shards ++ s!"import {ns}.Discovery{begin}\n"
    let mut shard := "module\n" ++ imports ++ header
    for index in [begin:min (begin + 8) counts.size] do
      shard := shard ++ s!"public theorem replay{index} : run {args} {counts[index]!} cursor{index} = some cursor{index + 1} := by\n  replay_normalized\n\n"
    IO.FS.writeFile (outputPath ++ s!"/Discovery{begin}.lean") (shard ++ s!"end {ns}\n")
  let mut output := "module\n" ++ shards ++ imports ++ header
  output := output ++ s!"public theorem discovery_exact : Exact {args} := by\n"
  output := output ++ "  refine "
  for index in [:counts.size] do
    if index + 1 == counts.size then
      output := output ++ s!".segment replay{index}\n\n"
    else
      output := output ++ s!".trans (.segment replay{index}) ?_\n  refine "
  output := output ++ s!"end {ns}\n"
  IO.FS.writeFile (outputPath ++ "/Discovery.lean") output

namespace Silmaril.SqliteLemon.NormalizationOrder

meta def writeOrder (label logicalExport outputPath discoveryPath : String)
    (profile : Profile) (lr : Witness) (source : ActionWitness) : IO Unit := do
  let grammar := profile.grammar
  let mut sourceIds : Std.HashMap String Nat := {}
  for index in [:lr.rowCount] do
    let some row := lr.rowAt index | throw (IO.userError s!"missing LR state {index}")
    sourceIds := sourceIds.insert (kernelText row.kernel) index
  let mut originalStates := #[]
  let mut retainedStates := #[]
  for line in ← IO.FS.lines logicalExport do
    if line.startsWith "state " then
      let kernel := (line.drop 6).toString
      let some index := sourceIds[kernel]? | throw (IO.userError s!"unknown LR kernel {kernel}")
      originalStates := originalStates.push index
    else if line.startsWith "runtime-state " then
      let kernel := (line.drop 14).toString
      let some index := sourceIds[kernel]? | throw (IO.userError s!"unknown retained kernel {kernel}")
      retainedStates := retainedStates.push index
  unless originalStates.size == lr.rowCount do
    throw (IO.userError "native state count differs")
  let candidate ← IO.ofExcept (constructFromGrammar grammar)
  let active := ({} : Std.HashMap RuleId Nat).insertMany
    (grammar.rules.toList.zipIdx.map fun (rule, index) => (rule.id, index))
  let runtimeToSource ← candidate.states.mapM fun state => do
    let kernel := kernelText (state.kernel.map fun item => ⟨active[item.rule]!, item.dot⟩)
    let some index := sourceIds[kernel]? | throw (IO.userError s!"unknown candidate kernel {kernel}")
    pure index
  let backwards ← permutation "runtime to source" runtimeToSource
  let order : StateOrder := ⟨backwards.toSource, backwards.toRuntime⟩
  let rows := order.relabel source.rows
  let original ← permutation "native discovery" (originalStates.map (order.toRuntime[·]!))
  let rank := Resort.rankUsing grammar (fun index => rows[index]?) original
  let after := #[0] ++ ((original.toRuntime.toList.drop 1).mergeSort fun left right =>
    decide ((rank left).Before (rank right))).toArray
  let sorted ← permutation "resorted" after
  let retained := profile.normalized.states
  unless retainedStates.map (order.toRuntime[·]!) == retained &&
      after.extract 0 retained.size == retained do
    throw (IO.userError "retained state order differs")
  let ns := s!"Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.{label}"
  let mut output :=
    "module\npublic import Silmaril.Formats.Lemon.Table.Runtime.Normalize.Certificate.Resort.Defs\n" ++
    "public import Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted.Defs\n\n" ++
    "/-! State permutations proposed from the pinned Lemon identity export. -/\n" ++
    s!"namespace {ns}\n\n" ++
    "open Silmaril.Formats.Lemon.Table.Runtime.Normalization\n" ++
    "open Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted (Profile)\n\n" ++
    "@[expose] public section\n\n" ++
    s!"def profile : Profile := .{label.toLower}\n\n"
  for (name, permutation) in [("order", order), ("original", original), ("sorted", sorted)] do
    output := output ++ s!"def {name} : StateOrder :=\n  ⟨" ++ reprStr permutation.toRuntime ++
      ",\n   " ++ reprStr permutation.toSource ++ "⟩\n\n"
  output := output ++ "def resort : Resort.Order := ⟨original, sorted, profile.normalized.states⟩\n\nend\n\n" ++
    s!"end {ns}\n"
  IO.FS.writeFile outputPath output
  writeDiscovery label discoveryPath grammar lr order original

end Silmaril.SqliteLemon.NormalizationOrder

open Silmaril.SqliteLemon.NormalizationOrder in
public meta def main (args : List String) : IO Unit := do
  match args with
  | ["default", source, layout, discovery] =>
    writeOrder "Default" source layout discovery .default defaultWitness
      Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Actions.Default.witness
  | ["extended", source, layout, discovery] =>
    writeOrder "Extended" source layout discovery .extended extendedWitness
      Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Actions.Extended.witness
  | _ => throw (IO.userError "expected PROFILE LOGICAL-EXPORT LAYOUT DISCOVERY-DIR")
