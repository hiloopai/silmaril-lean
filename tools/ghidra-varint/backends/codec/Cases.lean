module

public import Lean.Data.Json
public import Silmaril.Machine.Ghidra.Backends.Codec.Defs
import Silmaril.Machine.Ghidra.Varint.Codec.Trials
meta import Silmaril.Machine.Ghidra.Backends.Codec.Defs
meta import Silmaril.Machine.Ghidra.Varint.Codec.Trials

/-! Serialize the entire admitted graph and initial conditions. Expected
observations come from the raw packets and are written to a separate file. -/

open Lean (Json toJson)
open Silmaril.Machine.Ghidra.Varint.Codec
open Silmaril.Machine.Ghidra.Backends (Block Exit)
open Silmaril.Machine.Ghidra.Backends.Codec

private def registers : List (String × Nat) :=
  [("rdi", 8), ("rsi", 8), ("rsp", 8), ("rax", 8), ("rcx", 8), ("rdx", 8), ("r8", 8), ("r9", 8),
   ("cf", 1), ("of", 1), ("sf", 1), ("zf", 1), ("pf", 1)]

private def traceRow (frame : Nat × Regs × State) : List Nat :=
  let (pc, r, s) := frame
  [pc, r.rdi, r.rsi, r.rsp, r.rax, r.rcx, r.rdx, r.r8, r.r9,
    r.cf, r.of_, r.sf, r.zf, r.pf, s.events.size]

private def operand (v : Varnode) : Json :=
  let reg (name : String) := Json.arr #[.str "reg", .str name, toJson v.size]
  match v with
  | .RDI => reg "rdi"
  | .RSI | .ESI | .SIL => reg "rsi"
  | .RSP => reg "rsp"
  | .RAX | .EAX | .AL => reg "rax"
  | .RCX | .ECX | .CL => reg "rcx"
  | .RDX | .EDX | .DL => reg "rdx"
  | .R8 | .R8D | .R8B => reg "r8"
  | .R9 | .R9D => reg "r9"
  | .CF => reg "cf"
  | .OF => reg "of"
  | .SF => reg "sf"
  | .ZF => reg "zf"
  | .PF => reg "pf"
  | .RIP => reg "rip"
  | .k n x => .arr #[.str "imm", toJson x, toJson n]
  | .u i n => .arr #[.str "tmp", toJson i, toJson n]

deriving instance Lean.ToJson for Unary, Binary, Kind, Tag

private def action : Action → Json
  | .unary op d a => .arr #[toJson op, operand d, operand a]
  | .binary op d a b => .arr #[toJson op, operand d, operand a, operand b]
  | .load d a => .arr #[.str "LOAD_RAM", operand d, operand a]
  | .store a v => .arr #[.str "STORE_RAM", operand a, operand v]

private def terminator : Exit Varnode → Json
  | .ret => .arr #[.str "return"]
  | .jump pc => .arr #[.str "jump", toJson pc]
  | .branch cond yes no => .arr #[.str "branch", operand cond, toJson yes, toJson no]

private def block (b : Block Action Varnode) : Json :=
  Json.mkObj [("pc", toJson b.pc), ("body", toJson (b.body.map action)), ("exit", terminator b.exit)]

private def event (e : Event) : Json :=
  .arr #[toJson e.kind, toJson e.tag, toJson e.addr, toJson e.size, toJson e.value]

private def stateFields (s : State) : List (String × Json) :=
  let bytes := s.bytes.map fun b => (b.map UInt8.toNat).getD 256
  [("base", toJson s.base), ("bytes", toJson bytes), ("events", .arr (s.events.map event))]

private def fault : Fault → IO Json
  | .badLayout => pure (.arr #[.str "badLayout"])
  | .exhausted => pure (.arr #[.str "exhausted"])
  | .uninitialized addr => pure (.arr #[.str "uninitialized", toJson addr])
  | .bounds k addr n => pure (.arr #[.str "bounds", toJson k, toJson addr, toJson n])
  | e => throw (IO.userError s!"unexpected execution fault {repr e}")

private structure Probe where
  entry : Entry
  x : UInt64 := 0
  l : Layout := {}
  s : State := {}
  fuel : Nat := budget
  failure : Option Fault := none

private def input (q : Probe) : Json :=
  Json.mkObj ([("pc", toJson q.entry.pc), ("x", toJson q.x.toNat), ("fuel", toJson q.fuel),
    ("layout", toJson [q.l.buffer, q.l.result, q.l.rsp])] ++ stateFields q.s)

private def reader (wire : List UInt8) (l : Layout := {}) (s : State := {}) : Probe :=
  let bytes := wire.zipIdx.foldl (fun acc (b, i) =>
    acc.setIfInBounds (l.buffer - s.base + i) (some b)) s.bytes
  { entry := .get, l, s := { s with bytes } }

private def entries (x : UInt64) (l : Layout := {}) (s : State := {}) : List Probe :=
  [{ entry := .put, x, l, s }, { entry := .helper, x, l, s }, reader (Expected.encode x) l s]

-- Last mapped byte is 2^64 - 1. Test both a buffer and a wide result
-- touching that endpoint, with an existing event prefix and mixed cells.
private def high : Nat := 2^64 - 80
private def topBuffer : Layout := { buffer := high + 71, result := high + 4, rsp := high + 42 }
private def topResult : Layout := { topBuffer with buffer := high + 4, result := high + 72 }

private def seeded : State :=
  { base := high
    bytes := ((List.range 80).map fun i => if i % 3 == 0 then none else some i.toUInt8).toArray
    events := #[⟨.store, .scratch, high + 32, 1, 32⟩, ⟨.load, .scratch, high + 32, 1, 32⟩] }

private def failures : List Probe :=
  let bad : List Layout := [{ buffer := 25 }, { result := 54 }, { buffer := 64 }, { rsp := 9 },
    { buffer := 2^64 - 8 }, { result := 2^64 - 7 }, { rsp := 2^64 - 7 }]
  let missing := [0, 3, 8].flatMap fun i =>
    let q := reader (List.replicate i 128)
    [{ q with failure := some (.uninitialized (16 + i)) },
     { q with s.bytes := q.s.bytes.extract 0 (16 + i), failure := some (.bounds .load (16 + i) 1) }]
  let short := reader [128, 42]
  -- Check precedence over exhausted fuel and uninitialized input.
  bad.map (fun l => { entry := .get, l, fuel := 0, failure := some .badLayout }) ++ missing ++
    [{ entry := .put, l := { rsp := 9 }, failure := some .badLayout },
     { entry := .put, s.bytes := #[], failure := some (.bounds .store 16 1) },
     { entry := .put, x := 129, s.bytes := Array.replicate 17 none,
       failure := some (.bounds .store 17 1) },
     { entry := .put, x := 129, s.base := 17, failure := some (.bounds .store 16 1) },
     { entry := .put, x := 2^56, s.base := 20, failure := some (.bounds .store 19 1) },
     { entry := .helper, x := 2^55, s.bytes := Array.replicate 58 none,
       failure := some (.bounds .store 58 1) },
     { entry := .put, x := 16384, s.base := 17, failure := some (.bounds .store 16 1) },
     { short with s.bytes := short.s.bytes.extract 0 39, failure := some (.bounds .store 32 8) }]

private def probes : List Probe :=
  let nine := reader (List.replicate 9 255)
  ((2^55 : UInt64) :: Trials.words).flatMap (fun x => entries x) ++
    entries 0xffffffffffffffff topBuffer seeded ++ entries 129 topResult seeded ++
    [reader [128, 129, 255, 127, 255], reader (List.replicate 8 128 ++ [255, 42]),
     { entry := .get, fuel := 0, failure := some .exhausted },
     { entry := .put, x := 2^55, fuel := 132, failure := some .exhausted },
     { entry := .helper, x := 2^55, fuel := 127, failure := some .exhausted },
     { entry := .helper, x := 2^55, fuel := 128 },
     { nine with fuel := 66, failure := some .exhausted },
     { nine with fuel := 67 }] ++ failures

private def same {α : Type} [BEq α] : Except Fault α → Except Fault α → Bool
  | .ok a, .ok b => a == b
  | .error e, .error f => e == f
  | _, _ => false

private def agrees (q : Probe) (out : Except Fault (UInt64 × State)) : Bool :=
  match q.entry with
  | .put => same out (runPut q.x q.s q.l) && same out (Expected.put false q.l q.x q.s)
  | .helper => same out (runHelper q.x q.s q.l) && same out (Expected.put true q.l q.x q.s)
  | .get => same out (runGet q.s q.l) && same out (Expected.get q.l q.s)

private def expected (p : List Instr) (g : Graph) (pinned : Bool) (q : Probe) : IO Json := do
  let raw := source p q.entry q.l q.x q.s q.fuel
  let target := interpret g q.entry q.l q.x q.s q.fuel
  let out := observe q.entry raw
  unless same out (observe q.entry target) && raw.trace == target.trace &&
      same out (invoke p q.entry q.l q.x q.s q.fuel) do
    throw (IO.userError s!"Lean interpreter disagreement on {(input q).compress}")
  if pinned && q.failure != some .exhausted && !agrees q out then
    throw (IO.userError s!"public entry or wire expectation disagrees on {(input q).compress}")
  let trace := ("trace", toJson (raw.trace.map traceRow))
  match out with
  | .ok (n, s) =>
    unless q.failure.isNone do throw (IO.userError s!"missing {repr q.failure}")
    return Json.mkObj (trace :: ("value", toJson n.toNat) :: stateFields s)
  | .error f =>
    unless q.failure == some f && (f != .exhausted || raw.trace.length == q.fuel) &&
        (f != .badLayout || raw.trace.isEmpty) do
      throw (IO.userError s!"unexpected {repr f} or prefix on {(input q).compress}")
    return Json.mkObj [trace, ("fault", ← fault f)]

-- Disjoint paths isolate event-only, byte and wide-store changes in one image.
private def edits : List (Nat × List Op) :=
  [(59, ops59.zipIdx.filterMap fun (op, i) => if i ∈ [6, 8, 10] then none else some op),
   (248, [.unary .COPY (.u 0x6a00 1) (.k 1 0), .STORE_RAM .RDI (.u 0x6a00 1)]),
   (516, ops516 ++ [.binary .INT_AND .RDX .RDX (.k 8 127)])]

private def edit (changes : List (Nat × List Op)) : List Instr :=
  code.map fun i => { i with ops := (changes.lookup i.pc).getD i.ops }

private def mutations : List Probe :=
  [{ entry := .put, x := 42 }, { entry := .helper, x := 42 }, { entry := .put, x := 16384 },
   reader (List.replicate 9 255)]

private def checkMutations (p : List Instr) : IO Unit := do
  for raw in p :: edits.map (fun e => edit [e]) do
    let .error .profileMismatch := lower raw
      | throw (IO.userError "expected exact admission to reject a well-typed edit")
  for q in mutations do
    let .ok old := invoke code q.entry q.l q.x q.s | throw (IO.userError "original failed")
    let .ok out := invoke p q.entry q.l q.x q.s | throw (IO.userError "edit failed")
    let sensitive := match q.entry with
      | .get => Trials.bytes? out.2 q.l.result 8 == some (127 :: List.replicate 7 255)
      | .put | .helper =>
        if q.entry == .put && q.x == 42 then Trials.bytes? out.2 q.l.buffer 1 == some [0]
        else projectPut? (q.entry == .helper) q.l q.x q.s old == some out
    unless sensitive && old.1 == out.1 && old.2 != out.2 do
      throw (IO.userError s!"missing predicted edit effect on {(input q).compress}")

-- The external runner constructs its get inputs from the other backend's
-- actual outputs. Only the reference observations are written here.
private def roundTrips (dir : System.FilePath) (g : Graph) (cases : List Probe) : IO Unit := do
  IO.FS.withFile (dir / "roundtrip.expected.jsonl") .write fun file => do
    for q in cases do
      if q.entry == .get then continue
      let .ok (written, s) := invoke code q.entry q.l q.x q.s q.fuel | continue
      let .ok (consumed, final) := runGet s q.l | throw (IO.userError "round-trip get failed")
      let bytes := (List.range 8).map fun i => (q.x.toNat / 256^i).toUInt8
      unless consumed == written && Trials.bytes? final q.l.result 8 == some bytes &&
          final.events.back? == some ⟨.store, .result, q.l.result, 8, q.x.toNat⟩ do
        throw (IO.userError s!"incorrect round trip on {(input q).compress}")
      file.putStrLn (← expected code g true { entry := .get, l := q.l, s }).compress

private def emit (dir : System.FilePath) (name : String) (p : List Instr)
    (cases : List Probe) (pinned : Bool) : IO Unit := do
  let .ok g := if pinned then lower p else lowerEdits p
    | throw (IO.userError s!"{name} failed to lower")
  let program := Json.mkObj [("profile", toJson name), ("regs", toJson registers),
    ("blocks", toJson (g.map block)), ("cases", toJson (cases.map input))]
  IO.FS.writeFile (dir / s!"{name}.json") (program.compress ++ "\n")
  IO.FS.withFile (dir / s!"{name}.expected.jsonl") .write fun file => do
    for q in cases do file.putStrLn (← expected p g pinned q).compress
  if pinned then roundTrips dir g cases

public def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected one output directory")
  let dir := System.FilePath.mk path
  IO.FS.createDirAll dir
  emit dir "codec" code probes true
  let changed := edit edits
  checkMutations changed
  emit dir "mutations" changed mutations false
