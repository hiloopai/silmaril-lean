module

import all Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Writer.Defs

open Silmaril.Formats Silmaril.Formats.Parquet
open Arrow.RecursiveSchema
open RecursiveSchema RecursiveSchema.Tree

private def take {ε α : Type} [Repr ε] (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error cause => throw (IO.userError (reprStr cause))

private def refuse {ε α : Type} [DecidableEq ε] [Repr ε] (label : String)
    (result : Except ε α) (wanted : ε) : IO Unit := do
  let .error actual := result | throw (IO.userError s!"{label}: expected {repr wanted}")
  unless actual = wanted do throw (IO.userError s!"{label}: expected {repr wanted}, got {repr actual}")

private def checkPaths (output : Tree.Writer.Output) (expected : List (List String)) : IO Unit := do
  let [group] := output.metadata.rowGroups | throw (IO.userError "expected one group")
  unless group.columns.map (·.metadata.pathInSchema) == expected do
    throw (IO.userError "reopened footer has different column paths")

private def binary (name : Option String) : Field Binary.Kind := .node name true .binary []

private def list (name : String) (child : Field Binary.Kind) : Field Binary.Kind :=
  .node (some name) false (.wire .list) [child]

private def schemas : IO Unit := do
  let input : Physical.Writer.Input := ⟨⟨[list "items" (binary (some "payload"))]⟩,
    [⟨1, [[some (.list [none])]]⟩], false⟩
  refuse "outer LIST" (Physical.Writer.emit {} input) (.schema (.listElementName ["items", "list", "payload"]))
  refuse "schema-only outer LIST" (Physical.Writer.emit {} { input with groups := [] })
    (.schema (.listElementName ["items", "list", "payload"]))
  refuse "inner LIST under Struct" (Physical.Writer.emit {} ⟨⟨[list "items"
    (.node (some "element") false (.wire .struct) [list "inner" (binary (some "payload"))])]⟩, [], false⟩)
    (.schema (.listElementName ["items", "list", "element", "inner", "list", "payload"]))
  refuse "missing LIST child name" (Physical.Writer.emit {} ⟨⟨[list "items" (binary none)]⟩, [], false⟩)
    (.schema (.missingName ["items", "list"]))
  let canonical := [list "items" (list "element" (binary (some "element")))]
  checkPaths (← take (Physical.Writer.emit {} ⟨⟨canonical⟩, [⟨1, [[some (.list [some (.list [none])])]]⟩], false⟩))
    [["items", "list", "element", "list", "element"]]

  let signed : Tree.Writer.Input := ⟨⟨[.node (some "items") false Wire.Kind.list
    [.node (some "payload") true .int32 []]]⟩, [⟨1, [[some (.list [some (.int32 7)])]]⟩], false⟩
  let mixed : Tree.Mixed.Writer.Input := ⟨⟨[.node (some "items") false (LogicalKind.wire .list)
    [.node (some "payload") true .boolean []]]⟩, [⟨1, [[some (.list [some (.boolean true)])]]⟩], false⟩
  checkPaths (← take (Tree.Writer.emit {} signed)) [["items", "list", "payload"]]
  checkPaths (← take (Tree.Mixed.Writer.emit {} mixed)) [["items", "list", "payload"]]
  refuse "signed LIST arity" (Tree.Writer.emit {} { signed with schema := ⟨[.node (some "items") false .list []]⟩ })
    (.schema (.arity ["items"] .list 0))
  refuse "mixed LIST arity" (Tree.Mixed.Writer.emit {}
    { mixed with schema := ⟨[.node (some "items") false (.wire .list) []]⟩ })
    (.schema (.arity ["items"] .list 0))

private def leaf (byte : UInt8) : Option Physical.Rows.Value :=
  some (.leaf (.byteArray (Bytes.ofList [byte])))

private def largeRows : IO Unit := do
  let count := 1048576
  let nulls : Physical.Writer.Observation := ⟨count, List.replicate count [none]⟩
  let input : Physical.Writer.Input := ⟨⟨[binary (some "value")]⟩, [nulls], false⟩
  let output ← take (Physical.Writer.emit {} input)
  unless output.metadata.numRows == Int.ofNat count do throw (IO.userError "large group row count differs")

  let initialRows : List Physical.Rows.Row := List.replicate (count - 1) [none]
  let first : Physical.Writer.Observation := ⟨count, initialRows ++ [[leaf 0xfe]]⟩
  let second : Physical.Writer.Observation := ⟨count, initialRows ++ [[leaf 0xff]]⟩
  refuse "last row payload" (Physical.Writer.checkObservation first second) .readbackMismatch
  refuse "missing last row" (Physical.Writer.checkObservation first ⟨count, initialRows⟩) .readbackMismatch
  refuse "declared count" (Physical.Writer.checkObservation first ⟨count - 1, first.rows⟩) .readbackMismatch

private def largeList : IO Unit := do
  let count := 1048576
  let elements : Physical.Rows.Row := List.replicate count none
  let batch : Physical.Writer.Observation := ⟨1, [[some (.list elements)]]⟩
  let input : Physical.Writer.Input := ⟨⟨[list "items" (binary (some "element"))]⟩, [batch], false⟩
  let output ← take (Physical.Writer.emit {} input)
  checkPaths output [["items", "list", "element"]]
  let altered := List.replicate (count - 1) none ++ [some (.leaf (.byteArray .empty))]
  refuse "last LIST element is present empty Binary"
    (Physical.Writer.checkObservation batch ⟨1, [[some (.list altered)]]⟩) .readbackMismatch
  refuse "LIST versus Struct" (Physical.Writer.checkObservation batch ⟨1, [[some (.struct elements)]]⟩) .readbackMismatch

private def manyGroups : IO Unit := do
  let count := 1024
  let input : Physical.Writer.Input := ⟨⟨[binary (some "value")]⟩,
    ⟨1, [[leaf 0xfe]]⟩ :: List.replicate (count - 2) ⟨0, []⟩ ++ [⟨1, [[leaf 0xff]]⟩], false⟩
  let result ← take (Physical.Writer.emitChecked {} input)
  let source ← take (Physical.openFile {} result.built.output.bytes)
  unless source.snapshot.groupCount == count do throw (IO.userError "large file group count differs")
  let first ← take (Physical.Rows.readGroup source.schema {} 0)
  let last ← take (Physical.Rows.readGroup source.schema {} (count - 1))
  let _ ← take (Physical.Writer.checkObservation (Physical.Writer.observation first) ⟨1, [[leaf 0xfe]]⟩)
  let _ ← take (Physical.Writer.checkObservation (Physical.Writer.observation last) ⟨1, [[leaf 0xff]]⟩)
  let malformed := input.groups.take (count - 1) ++ [⟨1, []⟩]
  refuse "last group row count" (Physical.Writer.emit {} { input with groups := malformed })
    (.rowCount (count - 1) 1 0)

public def main : IO Unit := do
  schemas
  IO.println "LIST admission and signed/mixed predecessors passed"
  largeRows
  IO.println "1,048,576 Binary rows and last-row mismatch checks passed"
  largeList
  IO.println "1,048,576 Binary LIST elements and last-element mismatch checks passed"
  manyGroups
  IO.println "1,024 ordered groups passed"
