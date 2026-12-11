module

import Silmaril.Machine.Ghidra.Varint.Codec.Trials
meta import Silmaril.Machine.Ghidra.Varint.Codec.Trials

open Silmaril.Machine.Ghidra.Varint.Codec

private def replay (x : UInt64) (trace : Bool := false) : IO Unit := do
  for helper in [false, true] do
    let name := if helper then "putVarint64" else "sqlite3PutVarint"
    match Trials.replay helper {} x {} with
    | .error why => throw <| IO.userError s!"{name}({x}) failed. {why}"
    | .ok o =>
      if trace then
        let some wire := Trials.bytes? o.afterPut 16 o.written.toNat
          | throw <| IO.userError "Absent wire bytes"
        let some (_, projected) := projectPut? helper {} x {} (o.written, o.afterPut)
          | throw <| IO.userError "Projection rejected the raw put"
        let omitted := o.afterPut.events.size - projected.events.size
        IO.println s!"{name}({x})  put={o.written}  get={o.consumed}  groups={o.groups}  wire={wire}"
        IO.println s!"{o.final.events.size} raw events. Projection omits {omitted} flag reads."
        IO.println "index\tkind\tregion\taddress\twidth\tvalue"
        for (e, i) in o.final.events.toList.zipIdx do
          let kind := if e.kind == .load then "load" else "store"
          let tag := match e.tag with
            | .buffer => "buffer" | .scratch => "scratch" | .result => "result"
          IO.println s!"{i}\t{kind}\t{tag}\t{e.addr}\t{e.size}\t{e.value}"

/-- Check all short puts and exercise the interior of each larger
seven-bit band with a deterministic sequence of mixed-bit words. -/
private def sweep : IO Unit := do
  for x in [:16384] do replay x.toUInt64
  IO.println "All 16384 short words passed through both entries."
  let mut bits := (0x0123456789abcdef : UInt64)
  for k in [2:10] do
    let start := 2^(7*k)
    let stop := 2^(min 64 (7*k + 7))
    for _ in [:256] do
      bits := bits * 6364136223846793005 + 1442695040888963407
      replay (start + bits.toNat % (stop - start)).toUInt64
  IO.println "256 words in each of eight larger bands passed through both entries."

public def main (args : List String) : IO Unit := do
  let .ok _ := decode code | throw <| IO.userError "Rejected SQLite lift"
  match args with
  | [] =>
    for x in Trials.words do replay x
    IO.println s!"Both entry points passed {Trials.words.length} round trips each."
  | ["--trace", word] =>
    let some x := word.toNat? | throw <| IO.userError "Expected a decimal unsigned word"
    if x ≥ 2^64 then throw <| IO.userError "Word exceeds 64 bits"
    replay x.toUInt64 true
  | ["--sweep"] => sweep
  | _ => throw <| IO.userError "Use check.sh [--sweep | --trace WORD]"
