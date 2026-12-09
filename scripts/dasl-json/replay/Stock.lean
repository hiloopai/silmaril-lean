module

public import Lean.Data.Json

namespace DaslReplay.Stock

open Lean

/-- Use the stock parser for a document, or independently on each NDJSON line. -/
@[expose] public def decode (lines : Bool) (text : String) : Except String Json :=
  if lines then do
    let rows := if text.isEmpty then [] else text.splitOn "\n"
    let rows := if text.endsWith "\n" then rows.dropLast else rows
    return .arr (← rows.toArray.mapM Json.parse)
  else Json.parse text

@[expose] public def select (root : Json) (steps : Array Json) : Except String Json :=
  steps.foldlM (fun node step => do
    match step with
    | .str key => node.getObjVal? key
    | _ => node.getArrVal? (← step.getNat?)) root

private partial def count : Json → Nat
  | .arr values => values.foldl (fun n child => n + count child) 1
  | .obj fields => fields.foldl (fun n _ child => n + count child) 1
  | _ => 1

private def run (source mode plan : String) : IO Unit := do
  let start ← IO.monoNanosNow
  let input ← IO.FS.readFile source
  let readAt ← IO.monoNanosNow
  let root ← IO.ofExcept (decode (mode == "ndjson") input)
  let parsedAt ← IO.monoNanosNow
  let probes ← IO.ofExcept ((← IO.ofExcept (Json.parse plan)).getArr?)
  for probe in probes do
    let steps ← IO.ofExcept ((← IO.ofExcept (probe.getObjVal? "path")).getArr?)
    let expected ← IO.ofExcept (probe.getObjVal? "value")
    let actual ← IO.ofExcept (select root steps)
    unless actual == expected do
      throw (IO.userError s!"unexpected value for {Json.compress (.arr steps)}: {actual.compress}")
  let readPathsAt ← IO.monoNanosNow
  let nodes := count root
  let traversedAt ← IO.monoNanosNow
  IO.println s!"read_ns={readAt - start} parse_ns={parsedAt - readAt} lookup_ns={readPathsAt - parsedAt} traversal_ns={traversedAt - readPathsAt} nodes={nodes}"

end DaslReplay.Stock

public def main (args : List String) : IO Unit := do
  match args with
  | [source, mode, plan] => DaslReplay.Stock.run source mode plan
  | _ => throw (IO.userError "usage: Stock.lean SOURCE MODE PROBES_JSON")
