module

public import Silmaril.Wasm.Execution.ForthEngine.Source.Syntax

/-! # Two-pass assembly for the resident Forth interpreter -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Source

def addr (i : Nat) : Cell := BitVec.ofNat 32 i

def Action.pair (a : Action) : InstrPair := (a.op.tag, a.imm)
def transfer (op : Op) (i : Nat) : InstrPair := (op.tag, addr i)
def returnOp : InstrPair := (Op.ret.tag, 0)

def Block.width : Block → Nat
  | .empty => 0
  | .act _ | .call _ | .exit => 1
  | .seq a b => a.width + b.width
  | .branch a b | .whileDo a b => a.width + b.width + 2
  | .until a | .again a => a.width + 1

/-- Validate calls even in unreachable code and in hand-built syntax. -/
def Block.check (count : Nat) : Block → Except Error Unit
  | .call n => if n < count then .ok () else .error (.badCall n)
  | .seq a b | .branch a b | .whileDo a b => a.check count >>= fun _ => b.check count
  | .until a | .again a => a.check count
  | _ => .ok ()

abbrev Directory := Array (String × Nat)

/-- Instruction positions remain natural numbers until encoding. -/
def offsets (i : Nat) : List (String × Block) → List (String × Nat)
  | [] => []
  | (name, b) :: bs => (name, i) :: offsets (i + b.width + 1) bs

def position (d : Directory) (id : Nat) : Nat := (d[id]?.map Prod.snd).getD 0

/-- Raw lowering. Its caller must check definition ordinals and total code size.
A loop back edge never saves a return address. -/
def Block.emit (d : Directory) (i : Nat) : Block → List InstrPair
  | .empty => []
  | .act a => [a.pair]
  | .call n => [transfer .call (position d n)]
  | .exit => [returnOp]
  | .seq a b => a.emit d i ++ b.emit d (i + a.width)
  | .branch a b =>
    let other := i + 1 + a.width + 1
    [transfer .jz other] ++ a.emit d (i + 1) ++ [transfer .jump (other + b.width)] ++ b.emit d other
  | .until a => a.emit d i ++ [transfer .jz i]
  | .again a => a.emit d i ++ [transfer .jump i]
  | .whileDo a b =>
    let body := i + a.width + 1
    a.emit d i ++ [transfer .jz (body + b.width + 1)] ++ b.emit d body ++ [transfer .jump i]

def emitAll (d : Directory) (i : Nat) : List (String × Block) → List InstrPair
  | [] => []
  | (_, b) :: bs => b.emit d i ++ [returnOp] ++ emitAll d (i + b.width + 1) bs

def checkAll (count : Nat) : List (String × Block) → Except Error Unit
  | [] => .ok ()
  | (_, b) :: bs => b.check count >>= fun _ => checkAll count bs

structure Resident where
  code : List InstrPair
  /-- Empty name at ordinal zero followed by definitions in source order. -/
  directory : Directory
  deriving Repr, DecidableEq

/-- Entry after reset and loading. -/
def Resident.entry (_ : Resident) : Cell := 0

/-- Case-insensitive resident lookup. Latest definition wins. -/
def Resident.entry? (r : Resident) (name : String) : Option Cell :=
  (Silmaril.Calculi.Forth.lookup name.toLower r.directory.toList.reverse).map addr

def Program.body? (p : Program) (name : String) : Option Block :=
  Silmaril.Calculi.Forth.lookup name.toLower p.blocks.reverse

def Program.size (p : Program) : Nat := (p.blocks.map (fun (_, b) => b.width + 1)).sum

/-- Preflight the whole program before encoding any absolute address. -/
def assemble (p : Program) (limit : Nat := maxSlots.toNat) : Except Error Resident := do
  let cap := min limit maxSlots.toNat
  if p.size > cap then throw (.codeSize p.size cap)
  let d := (offsets 0 p.blocks).toArray
  checkAll d.size p.blocks
  return ⟨emitAll d 0 p.blocks, d⟩

/-- Assemble once. The same code can be entered at the top level or at any
named definition. Pass the chosen engine's `bounds.code.toNat` as `limit`. -/
def compile (ws : Words.Table) (text : String) (limit : Nat := maxSlots.toNat) :
    Except Error Resident := do
  assemble (← parse ws text) limit

/-- Old ordinals are unchanged. The new top level has ordinal `p.blocks.length`. -/
def Program.join (p q : Program) : Program :=
  ⟨p.main, p.defs ++ q.blocks⟩

structure Extension where
  /-- The complete program after successful append. -/
  resident : Resident
  /-- Append just these pairs, in order, without resetting the engine. -/
  delta : List InstrPair
  /-- Enter this PC to execute the new top level with the current data stack. -/
  entry : Cell
  deriving Repr, DecidableEq

/-- New calls are numbered relative to the combined dictionary. Only the
new bodies are checked and emitted. The limit applies to the whole program. -/
def Resident.assembleMore (r : Resident) (q : Program) (limit : Nat := maxSlots.toNat) :
    Except Error Extension := do
  let size := r.code.length + q.size
  let cap := min limit maxSlots.toNat
  if size > cap then throw (.codeSize size cap)
  let d := r.directory ++ (offsets r.code.length q.blocks).toArray
  checkAll d.size q.blocks
  let delta := emitAll d r.code.length q.blocks
  return ⟨⟨r.code ++ delta, d⟩, delta, addr r.code.length⟩

/-- Supply the original ordered import table. Earlier definitions are
available immediately and new definitions can shadow them. -/
def Resident.extend (r : Resident) (ws : Words.Table) (text : String)
    (limit : Nat := maxSlots.toNat) : Except Error Extension := do
  let q ← readAfter (r.directory.toList.map Prod.fst) ws text
  r.assembleMore q limit

end Silmaril.Wasm.Execution.ForthEngine.Source
