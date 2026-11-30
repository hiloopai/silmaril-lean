module

public meta import Lean.Data.Json
public meta import Silmaril.Formats.Dasl.CallComponent.Compact.Defs

open Lean Silmaril Silmaril.Formats.Dasl

private meta partial def jsonValue {Ref Name : Type} : Json → Except String (Tree Ref Name)
  | .str text => pure (.string text)
  | .null => pure .null
  | .arr values => do
    let items ← values.mapM jsonValue
    return .list items.size (fun i => items[i])
  | _ => throw "expected strings, arrays or null"

private meta partial def toInline : Shallow Wire.Cid → Option Value
  | .string text => some (.string text)
  | .null => some .null
  | .list n children => do
    let items ← (Array.ofFn (n := n) children).mapM toInline
    return .list items.size (fun i => items[i])
  | _ => none

/-- Match Python's compact UTF-8 JSON spelling, including its short control escapes. -/
private meta def quote (s : String) : String :=
  (s.foldl (fun acc c => match c with
    | '\x08' => acc ++ "\\b"
    | '\x09' => acc ++ "\\t"
    | '\x0c' => acc ++ "\\f"
    | _ => Lean.Json.escape (String.singleton c) acc) "\"").push '"'

private meta partial def graphJson : Shallow Wire.Cid → Except String String
  | .string text => pure (quote text)
  | .list n items => do
    let fields ← (Array.ofFn (n := n) items).mapM graphJson
    return "[" ++ String.intercalate "," fields.toList ++ "]"
  | _ => throw "unexpected non-text leaf in the graph codec"

private meta def readJson (path : String) : IO Json := do
  let source ← IO.FS.readFile path
  IO.ofExcept <| (Json.parse source).mapError fun message => s!"{path}: {message}"

private meta def loadValue {Ref Name : Type} (path : String) : IO (Tree Ref Name) := do
  IO.ofExcept (jsonValue (← readJson path))

private meta def checkCase (graphId : String) (graph : Semantics.CallComponent.Graph String String String)
    (fields : Json) : IO Unit := do
  let .arr #[.str name, .str decoder, .str mode, .str valuePath, .str wirePath,
      ingressPath, .str expected] := fields | throw (IO.userError "invalid case row")
  let start ← IO.monoMsNow
  let bytes ← IO.FS.readBinFile wirePath
  let lifted ←
    if decoder == "direct" then pure (Wire.parse? bytes)
    else if decoder == "compare" then do
      let candidate ← loadValue valuePath
      pure (if CallComponent.wireMatches candidate bytes then some candidate else none)
    else throw (IO.userError "invalid decoder")
  let decoded ← IO.monoMsNow
  let outcome ← match lifted >>= toInline with
    | none => pure "wire rejected"
    | some value =>
      if mode == "legacy" then
        pure (if (CallComponent.readChecked graphId graph value).isSome then "accepted" else "cut rejected")
      else if mode == "compact" then do
        let .str path := ingressPath | throw (IO.userError "compact case needs an ingress companion")
        let ingress ← loadValue path
        pure (if (CallComponent.readCompact graphId graph value ingress).isSome then "accepted" else "cut rejected")
      else throw (IO.userError "invalid cut checker")
  let done ← IO.monoMsNow
  unless outcome == expected do
    throw (IO.userError s!"{name}: expected {expected}, got {outcome}")
  IO.println s!"{name}: {outcome} | {bytes.size} bytes | wire {decoded - start} ms | cut and companion {done - decoded} ms"

public meta def main (args : List String) : IO Unit := do
  let [graphPath, planPath] := args | throw (IO.userError "usage: Check GRAPH_JSON REPLAY_PLAN")
  let start ← IO.monoMsNow
  let source ← IO.FS.readFile graphPath
  let value : Value ← IO.ofExcept ((Json.parse source).bind jsonValue)
  let some checked := CallGraph.fromDasl? value
    | throw (IO.userError "base graph codec rejected the supplied graph")
  let canonical ← IO.ofExcept (graphJson (CallGraph.toDasl checked))
  unless canonical == source do
    throw (IO.userError "checked graph does not reproduce the normalized input JSON")
  let digest ← IO.Process.run { cmd := "sha256sum" } (some canonical)
  let graphId := "sha256:" ++ String.ofList (digest.toList.take 64)
  let graph := CallComponent.projectGraph checked
  let .arr cases ← readJson planPath | throw (IO.userError "invalid replay plan")
  let done ← IO.monoMsNow
  IO.println s!"{graphId} | {graph.nodes.length} graph nodes | {graph.sites.length} sites | graph {done - start} ms"
  for fields in cases do
    checkCase graphId graph fields
