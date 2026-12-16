module

public import Lean
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoPV.Defs
meta import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoPV.Defs

set_option autoImplicit false

open Lean Silmaril.Machine.Ghidra.Varint
open VexGhidra.AutoPV

public instance : ToJson UInt8 := ⟨fun x => toJson x.toNat⟩
public instance : FromJson UInt8 := ⟨fun j => do
  let n ← j.getNat?
  unless n < 256 do throw "invalid byte"
  return n.toUInt8⟩

deriving instance ToJson, FromJson for Codec.Kind, Codec.Tag, Codec.Event, Codec.State,
  Codec.Layout, Codec.Regs, Codec.Varnode, Codec.Unary, Codec.Binary, Codec.Op, Codec.Instr
deriving instance ToJson for Codec.Fault, VexGhidra.AutoPV.Expr

/-- Serialize the straight-line spine iteratively. Trap continuations are unreachable. -/
def bodyRows (acc : Array Json) : Body → Array Json
  | .check ok k => bodyRows (acc.push (row "check" [("ok", toJson ok)])) k
  | .wrTmp w x k => bodyRows (acc.push (row "wrTmp" [("width", toJson w), ("value", toJson x)])) k
  | .load8 a k => bodyRows (acc.push (row "load8" [("address", toJson a)])) k
  | .put d x k => bodyRows (acc.push (row "put" [("cell", toJson d), ("value", toJson x)])) k
  | .storeLE a n x k => bodyRows (acc.push (row "storeLE"
      [("address", toJson a), ("bytes", toJson n), ("value", toJson x)])) k
  | .exit x t k => bodyRows (acc.push (row "exit" [("guard", toJson x), ("taken", toJson t)])) k
  | .jump t => acc.push (row "jump" [("pc", toJson t)])
  | .fall => acc.push (row "fall" [])
  | .ret => acc.push (row "ret" [])
  | .trap _ => acc.push (row "trap" [])
where
  row (tag : String) (fields : List (String × Json)) : Json :=
    Json.mkObj [(tag, Json.mkObj fields)]

def blockJson (b : Block) : Json :=
  Json.mkObj [("address", toJson b.address), ("length", toJson b.length),
    ("body", Json.arr (bodyRows #[] b.body))]

structure Request where
  program : List Codec.Instr
  layout : Codec.Layout
  regs : Codec.Regs
  memory : Codec.State
  fuel : Nat
  pc : Nat
  deriving FromJson, ToJson

def resultJson : Except Codec.Fault (Codec.Regs × Codec.State) → Json
  | .ok (r, m) => Json.mkObj [("regs", toJson r), ("memory", toJson m)]
  | .error f => Json.mkObj [("error", toJson f)]

def translateFile (input : String) : Except String Json := do
  let j ← Json.parse input
  let q : Request ← fromJson? j
  unless toJson q == j do throw "noncanonical or extra fields"
  let code := q.program.map VexGhidra.AutoPV.compile
  let expected := resultJson (Codec.execute q.program q.layout q.fuel q.pc q.regs q.memory)
  let target := resultJson (execute code q.layout q.fuel q.pc q.regs q.memory)
  unless target == expected do throw "Lean source and AutoPV disagree"
  return Json.mkObj [("blocks", toJson (code.map blockJson)), ("expected", expected)]

public def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let input ← stdin.getLine
    if input.isEmpty then break
    match translateFile input with
    | .error msg => throw (IO.userError msg)
    | .ok j => IO.println j.compress
