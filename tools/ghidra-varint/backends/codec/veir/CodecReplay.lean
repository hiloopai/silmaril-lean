module

import CodecRunner
import Veir.Input
import Veir.Panic
import Lean.Data.Json

open Veir GhidraReplay.Codec
open Lean (Json toJson)

private structure Case where
  pc : Nat
  fuel : Nat
  x : Nat
  base : Nat
  layout : Array Nat
  bytes : Array Nat
  events : Array Json
  deriving Lean.FromJson

private abbrev Labels := Std.HashMap BlockPtr Nat

/-- Only IMARK entries take the 13-register vector. Match them with
the source in function order, ignoring guard and event continuations. -/
private def markers (ctx : WfIRContext OpCode) (fn : OperationPtr) (pcs : Array Nat) :
    Except String (BlockPtr × Labels) := do
  unless fn.getOpType! ctx.raw == .func .func do throw "expected func.func"
  let some entry := (fn.getRegion! ctx.raw 0).getFirstBlock! ctx.raw | throw "no entry"
  unless entry.getNumArguments! ctx.raw == 9 do throw "wrong entry signature"
  let mut b := entry.getNextBlock! ctx.raw
  let mut labels : Labels := {}
  for _ in [:ctx.raw.blocks.size] do
    let some ptr := b | break
    match ptr.getNumArguments! ctx.raw with
    | 13 =>
      let some pc := pcs[labels.size]? | throw "extra IMARK"
      labels := labels.insert ptr pc
    | 0 | 3 | 5 => pure ()
    | _ => throw "wrong continuation signature"
    b := ptr.getNextBlock! ctx.raw
  unless b.isNone && labels.size == pcs.size do throw "wrong CFG shape"
  return (entry, labels)

private def int (width value : Nat) : RuntimeValue :=
  .int width (.val (BitVec.ofNat width value))

private def unsigned : RuntimeValue → Except String Nat
  | .int _ (.val v) => .ok v.toNat
  | _ => .error "poison or non-integer observation"

private def event (fields : Array Nat) : Except String Json := do
  let [k, t, addr, size, value] := fields.toList | throw "wrong event shape"
  let some kind := #["load", "store"][k]? | throw "invalid access kind"
  let some tag := #["buffer", "result", "scratch"][t]? | throw "invalid region tag"
  return .arr #[.str kind, .str tag, toJson addr, toJson size, toJson value]

/-- Allocate caller bytes and a parallel map of initialized bytes.
An absent byte starts as native poison, with a zero flag. -/
private def allocate (bytes : Array Nat) : Interp (MemoryState × UInt64 × UInt64) := do
  let (mem, p) ← MemoryState.empty.alloc bytes.size.toUInt64
  let (mem, q) ← mem.alloc bytes.size.toUInt64
  let mut mem := mem
  for i in [:bytes.size] do
    let v := bytes[i]!
    if v != 256 then mem ← mem.llvmStore (p.addBytes i) (int 8 v)
    mem ← mem.llvmStore (q.addBytes i) (int 8 (if v == 256 then 0 else 255))
  return (mem, p.address, q.address)

private def cells (mem : MemoryState) (p q : UInt64) (size : Nat) : Except String (Array Nat) := do
  let mut bytes := #[]
  for i in [:size] do
    let flag := mem.byte (q + i.toUInt64)
    let cell := mem.byte (p + i.toUInt64)
    unless flag.poison == 0 && (flag.value == 0 || flag.value == 255) &&
        cell.poison == 255 - flag.value do throw s!"inconsistent initialized flag at {i}"
    bytes := bytes.push (if flag.value == 0 then 256 else cell.value.toNat)
  return bytes

private def observe {ctx : WfIRContext OpCode} (c : Case) (labels : Labels) (p q : UInt64)
    (hist : History) (result : Option (InterpreterState ctx × Array RuntimeValue)) :
    Except String Json := do
  let mut trace : Array (Array Nat) := #[]
  let mut events := c.events
  let mut pc := none
  for (block, args) in hist do
    if let some addr := labels[block]? then
      let vals ← args.mapM unsigned
      if let some previous := pc then
        trace := trace.push (#[previous] ++ vals ++ #[events.size])
      pc := some addr
    else if args.size == 5 then
      events := events.push (← event (← args.mapM unsigned))
  let fault := fun (why : Array Json) => Json.mkObj [("trace", toJson trace), ("fault", .arr why)]
  let some (state, values) := result | return fault #[.str "exhausted"]
  let vals ← values.mapM unsigned
  unless vals.size == 15 do throw "wrong return arity"
  let v := vals[1]!
  match vals[0]! with
  | 0 =>
    let some previous := pc | throw "return before any IMARK"
    trace := trace.push (#[previous] ++ vals.extract 2 vals.size ++ #[events.size])
    let bytes ← cells state.memory p q c.bytes.size
    return Json.mkObj [("trace", toJson trace), ("events", .arr events), ("value", toJson v),
      ("base", toJson c.base), ("bytes", toJson bytes)]
  | 1 => return fault #[.str "badLayout"]
  | 2 => return fault #[.str "uninitialized", toJson v]
  | 3 | 4 =>
    let kind := if vals[0]! == 3 then "load" else "store"
    return fault #[.str "bounds", .str kind, toJson v, toJson vals[2]!]
  | _ => throw "unknown diagnostic"

private def diagnostic (source : Input.SourceInfo) (op : Option OperationPtr)
    (msg : String) : String :=
  (op.map (fun p => source.formatAt p "error" msg)).getD msg

private def replay (ctx : WfIRContext OpCode) (source : Input.SourceInfo)
    (entry : BlockPtr) (labels : Labels) (c : Case) : Except String Json := do
  let .ok (mem, data, flags) := allocate c.bytes | throw "cannot initialize caller memory"
  let args := #[c.pc, c.x] ++ c.layout ++ #[c.base, c.bytes.size, data.toNat, flags.toNat]
  if h : entry.InBounds ctx.raw then
    let ticks := (c.fuel + 1) * (ctx.raw.blocks.size + 1)
    match run labels.contains ticks c.fuel entry (args.map (int 64)) ⟨.empty ctx, mem⟩ h with
    | .ok (hist, result) => observe c labels data flags hist result
    | .ub op => throw (diagnostic source op "VeIR undefined behavior")
    | .fail op => throw (diagnostic source op "VeIR interpreter failure")
  else throw "invalid entry pointer"

public def main (args : List String) : IO Unit := do
  enableExitOnPanic
  let [input, mlir] := args | throw (IO.userError "expected cases.json and program.mlir")
  let (ctx, fn, source) ← IO.ofExcept (← Input.parseSourceFile (some mlir)
    (allowUnregisteredDialect := false) (verifyAfterParse := true))
  let cfg ← IO.ofExcept (Json.parse (← IO.FS.readFile input))
  let blocks ← IO.ofExcept (cfg.getObjValAs? (Array Json) "blocks")
  let pcs ← IO.ofExcept (blocks.mapM (·.getObjValAs? Nat "pc"))
  let (entry, labels) ← IO.ofExcept (markers ctx fn pcs)
  let cases ← IO.ofExcept (cfg.getObjValAs? (Array Case) "cases")
  for c in cases do
    IO.println (← IO.ofExcept (replay ctx source entry labels c)).compress
