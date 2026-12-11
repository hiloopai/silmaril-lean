module

public import Silmaril.Machine.Ghidra.Backends.Defs
public import Lean.Data.Json
meta import Silmaril.Machine.Ghidra.Backends.Defs

/-! Emit a checked CFG and its inputs separately from the raw interpreter's
expected post-instruction states. The external backends read only the inputs. -/

open Silmaril.Machine.Ghidra.Varint
open Silmaril.Machine.Ghidra.Backends
open Lean (Json toJson)

private def registers : List (String × Nat) :=
  [("rdi", 8), ("rax", 8), ("cf", 1), ("of", 1), ("sf", 1), ("pf", 1), ("zf", 1)]

private def values (r : Regs) : List Nat :=
  [r.rdi, r.rax, r.cf, r.of_, r.sf, r.pf, r.zf]

private def operand (v : Varnode) : Json :=
  let reg (name : String) := Json.arr #[.str "reg", .str name, toJson v.size]
  match v with
  | .RDI => reg "rdi"
  | .RAX | .EAX => reg "rax"
  | .CF => reg "cf"
  | .OF => reg "of"
  | .SF => reg "sf"
  | .PF => reg "pf"
  | .ZF => reg "zf"
  | .RSP => reg "rsp"
  | .RIP => reg "rip"
  | .k n x => .arr #[.str "imm", toJson x, toJson n]
  | .u i n => .arr #[.str "tmp", toJson i, toJson n]

deriving instance Lean.ToJson for Unary, Binary

private def action : Action → Json
  | .unary op dst a => .arr #[toJson op, operand dst, operand a]
  | .binary op dst a b => .arr #[toJson op, operand dst, operand a, operand b]

private def terminator : Exit Varnode → Json
  | .ret => .arr #[.str "return"]
  | .jump pc => .arr #[.str "jump", toJson pc]
  | .branch cond yes no => .arr #[.str "branch", operand cond, toJson yes, toJson no]

private def block (b : Block Action Varnode) : Json :=
  Json.mkObj [("pc", toJson b.pc), ("body", toJson (b.body.map action)),
    ("exit", terminator b.exit)]

private structure Probe where
  regs : Regs
  pc : Nat := 0
  fuel : Nat := budget
  exhausted : Bool := false

private def input (q : Probe) : Json :=
  Json.mkObj [("pc", toJson q.pc), ("fuel", toJson q.fuel), ("regs", toJson (values q.regs))]

private def word (x : Nat) : Probe := { regs.rdi := x }

private def probes : List Probe :=
  let edges := (List.range 9).flatMap fun i =>
    let cut := 128 ^ (i + 1)
    [cut - 1, cut, cut + 1]
  let samples := [0, 1, 0x0123456789abcdef, 0xfedcba9876543210, 0xffffffffffffffff]
  let arbitrary : Regs := ⟨129, 0x89abcdef12345678, 0xff, 0x25, 0x50, 0x33, 0x80⟩
  -- Start at every marker, including unreachable padding and both returns.
  (samples ++ edges).map word ++
    code.map (fun i => { pc := i.pc, regs := arbitrary }) ++
    [{ pc := 16, regs := { rdi := 7, rax := 0x12345678ffffffff } },
     { pc := 16, regs := { rdi := 7, rax := 0x123456787fffffff } },
     { word 0 with fuel := 0, exhausted := true },
     { word 0 with fuel := 3, exhausted := true },
     { word 0 with fuel := 4 },
     { word (2^63) with fuel := budget - 1, exhausted := true }]

private def edit (pc : Nat) (ops : List Op) : List Instr :=
  code.map fun i => if i.pc = pc then { i with ops } else i

private def shifted : List Instr :=
  edit 19 (.binary .INT_AND (.u 0x6e800 4) (.k 4 8) (.k 4 63) :: ops0.drop 1)

private def redirected : List Instr :=
  edit 23 (ops23.take 1 ++ [.CBRANCH 32 (.u 0x12880 1)])

-- Replace the RAX zero extension with an EAX write. A shift count
-- truncated to 32 bits would leave the low half unchanged.
private def aliased : List Instr :=
  edit 16 (ops16.take 3 ++ [.binary .INT_RIGHT .EAX .EAX (.k 8 (2 ^ 32))] ++ ops16.drop 4)

private def traceRows (trace : List (Nat × Regs)) : List (List Nat) :=
  trace.map fun (pc, r) => pc :: values r

private def sameResult : Except Fault Regs → Except Fault Regs → Bool
  | .ok a, .ok b => values a == values b
  | .error a, .error b => a == b
  | _, _ => false

private def expected (is : List Instr) (cfg : Graph) (q : Probe) : IO Json := do
  let raw := source is q.fuel q.pc q.regs
  let lowered := interpret cfg q.fuel q.pc q.regs
  let rows := traceRows raw.trace
  unless sameResult raw.result (execute is q.fuel q.pc q.regs) &&
      sameResult raw.result lowered.result && rows == traceRows lowered.trace do
    throw (IO.userError s!"Lean interpreter disagreement on {(input q).compress}")
  let status ← match raw.result with
    | .ok r => do
      if q.exhausted then throw (IO.userError "expected fuel exhaustion")
      if q.pc == 0 && is == code then
        let .ok (n, ()) := runLength q.regs.rdi.toUInt64 ()
          | throw (IO.userError "runLength failed")
        unless r.rax == n.toNat do throw (IO.userError "RAX disagrees with runLength")
      pure "ok"
    | .error .exhausted => do
      unless q.exhausted && rows.length == q.fuel do
        throw (IO.userError "unexpected exhaustion or incorrect prefix length")
      pure "exhausted"
    | .error e => throw (IO.userError s!"unexpected raw fault {repr e}")
  return Json.mkObj [("status", toJson status), ("trace", toJson rows)]

private def emit (dir : System.FilePath) (name : String) (is : List Instr)
    (cases : List Probe) (checkCount : Nat) : IO Unit := do
  let cfg ← match lower is with
    | .ok g => pure g
    | .error e => throw (IO.userError s!"{name} failed to lower with {repr e}")
  -- All suites include 16384. Require each edit to change its answer.
  let .ok r := execute is budget 0 { rdi := 16384 }
    | throw (IO.userError s!"{name} failed on 16384")
  unless r.rax == checkCount do throw (IO.userError s!"{name} miscounted 16384")
  let program := Json.mkObj [("regs", toJson registers), ("blocks", toJson (cfg.map block)),
    ("cases", toJson (cases.map input))]
  let outputs ← cases.mapM (expected is cfg)
  IO.FS.writeFile (dir / s!"{name}.json") (program.compress ++ "\n")
  IO.FS.writeFile (dir / s!"{name}.expected.jsonl")
    (String.join (outputs.map fun row => row.compress ++ "\n"))

public def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected one output directory")
  let dir := System.FilePath.mk path
  IO.FS.createDirAll dir
  let edits := [0, 128, 16384, 32768, 2^63, 0xffffffffffffffff].map word
  emit dir "length" code probes 3
  emit dir "shift" shifted edits 2
  emit dir "branch" redirected edits 2
  let alias : Probe := { pc := 16, regs := { rdi := 7, rax := 0x123456787fffffff } }
  let .ok r := execute aliased alias.fuel alias.pc alias.regs
    | throw (IO.userError "alias probe failed")
  unless r.rax == 0x1234567800000000 do throw (IO.userError "incorrect partial write")
  emit dir "alias" aliased (alias :: edits) 0
