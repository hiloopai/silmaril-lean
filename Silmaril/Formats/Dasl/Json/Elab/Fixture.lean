module

public import Silmaril.Formats.Dasl.Json.Source.Thms
public import Silmaril.Formats.Dasl.Json.Certificate.Thms
meta import Silmaril.Formats.Dasl.Json.Elab

namespace Silmaril.Formats.Dasl.Json.Checks

dasl_json Example from_text
  " {\"z\":null,\"a\":[0,true,{\"late\":\"\\uD83D\\uDE00\",\"number\":1E+003}],\"empty\":{}}\r\n"
  paths [nullValue = ["z"], missing = ["missing"], cross = ["a", 2, "late"],
         number = ["a", 2, "number"], wrongKind = ["a", "late"], outOfBounds = ["a", 3],
         whole = [], emptyObject = ["empty", "x"]]

dasl_json Rows from_text "{\"before\":false}\r\n{\"n\":null}\n[false,-0]" as_ndjson
  paths [last = [2, 1], nullValue = [1, "n"], missing = [3]]

dasl_json Empty from_text "" as_ndjson paths [missing = [0]]

dasl_json Edited from_text "{\"z\":true}" paths [value = ["z"]]

example : Source.TextAt Edited.source 5 "true" := rfl
example : ¬ Source.TextAt Edited.source 5 "null" := by
  change some 0x65757274 ≠ some 0x6c6c756e
  decide

/-- error: duplicate decoded JSON key "a" at byte 10 -/
#guard_msgs in
dasl_json Duplicate from_text "{\"a\":null,\"\\u0061\":true}"

-- A rejected import releases the declaration names for a corrected retry.
dasl_json Duplicate from_text "{\"a\":false}" paths [value = ["a"]]

/-- error: unsupported JSON key at byte 1 -/
#guard_msgs in
dasl_json InvalidKey from_text "{\"\\uD800\":null}"

/-- error: unsupported JSON scalar at byte 0 -/
#guard_msgs in
dasl_json InvalidString from_text "\"\\uD800\""

/-- error: expected a JSON value at byte 5 -/
#guard_msgs in
dasl_json BlankLine from_text "null\n\ntrue\n" as_ndjson

/-- error: expected a JSON value at byte 6 -/
#guard_msgs in
dasl_json TrailingComma from_text "[null,]"

-- The key token starts at byte 4094. The late array follows the second 4096-byte leaf.
run_cmd do
  let fields := fun (start count : Nat) => String.join ((List.range count).reverse.map fun i =>
    s!"\"k{start + i}\":\"{String.ofList (List.replicate 54 'x')}\",")
  let beforeCross := "{" ++ fields 10 64
  let gap := String.ofList (List.replicate (4094 - beforeCross.utf8ByteSize) ' ')
  let wire := Lean.Syntax.mkStrLit (beforeCross ++ gap ++ "\"cross\":[true,null,{\"number\":1E+003}]," ++
    fields 100 66 ++ "\"late\":[0,1,{\"target\":\"checked\"}]}")
  let root := Lean.mkIdent `WideAcross
  let cross := Lean.mkIdent `cross
  let late := Lean.mkIdent `late
  let absent := Lean.mkIdent `absent
  Lean.Elab.Command.elabCommand (← `(dasl_json $root:ident from_text $wire:str paths [
    $cross:ident = ["cross", 2, "number"], $late:ident = ["late", 2, "target"],
    $absent:ident = ["late", 3]]))

example : Source.TextAt WideAcross.source 4094 "\"cross\"" := rfl
example : 8192 < WideAcross.source.len := by
  rw [WideAcross.sourceSize]
  decide

end Silmaril.Formats.Dasl.Json.Checks
