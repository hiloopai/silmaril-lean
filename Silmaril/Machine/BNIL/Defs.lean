module

public import Std

@[expose] public section

namespace Silmaril.Machine.BNIL

inductive Endian where
  | little | big
  deriving BEq, Repr, Inhabited

inductive Unary where
  | not
  deriving BEq, Repr, Inhabited

inductive Binary where
  | add | sub | and | or | xor | shl | lshr | ashr
  | eq | ne | ult | ule | ugt | uge | slt | sle | sgt | sge
  deriving BEq, Repr, Inhabited

def Binary.comparison : Binary → Bool
  | .eq | .ne | .ult | .ule | .ugt | .uge | .slt | .sle | .sgt | .sge => true
  | _ => false

inductive Cast where
  | zext | sext | trunc
  deriving BEq, Repr, Inhabited

/-- Widths are in bits. The executable profile uses widths 1 through 64.
Variables are local slots. Every read declares the width at which it is observed. -/
inductive Expr where
  | literal (bits : Nat) (value : UInt64)
  | var (bits slot : Nat)
  | unary (op : Unary) (arg : Expr)
  | binary (op : Binary) (lhs rhs : Expr)
  | cast (kind : Cast) (bits : Nat) (arg : Expr)
  | select (cond yes no : Expr)
  deriving Inhabited, Repr

def Expr.width : Expr → Nat
  | .literal width _ | .var width _ | .cast _ width _ => width
  | .unary _ arg => arg.width
  | .binary op lhs _ => if op.comparison then 1 else lhs.width
  | .select _ yes _ => yes.width

inductive Stmt where
  | assign (dst : Nat) (value : Expr)
  | load (dst : Nat) (width : Nat) (endian : Endian) (addr : Expr)
  | store (width : Nat) (endian : Endian) (addr value : Expr)
  | call (dst target : Nat) (args : List Expr)
  deriving Inhabited, Repr

structure Phi where
  dst : Nat
  incoming : List (Nat × Nat)
  deriving Inhabited, Repr

inductive Term where
  | br (dst : Nat)
  | condBr (cond : Expr) (yes no : Nat)
  | ret (value : Expr)
  | tailCall (target : Nat) (args : List Expr)
  | trap
  deriving Inhabited, Repr

structure Block where
  label : Nat
  phis : List Phi := []
  body : List Stmt
  term : Term
  deriving Inhabited, Repr

structure Function where
  params : List Nat
  locals : Nat
  blocks : Array Block
  deriving Inhabited, Repr

structure Program where
  functions : Array Function
  deriving Inhabited, Repr

def Expr.validate (locals : Nat) : Expr → Except String Unit
  | .literal width _ => do
    unless 0 < width && width <= 64 do throw "invalid literal width"
  | .var width slot => do
    unless 0 < width && width <= 64 && slot < locals do throw "invalid variable"
  | .unary _ arg => arg.validate locals
  | .binary op lhs rhs => do
    lhs.validate locals
    rhs.validate locals
    let isShift := op == .shl || op == .lshr || op == .ashr
    unless isShift || lhs.width == rhs.width do throw "operand width mismatch"
  | .cast kind width arg => do
    arg.validate locals
    unless 0 < width && width <= 64 do throw "invalid cast width"
    unless (if kind == .trunc then width <= arg.width else arg.width <= width) do
      throw "cast width does not match its direction"
  | .select cond yes no => do
    cond.validate locals
    yes.validate locals
    no.validate locals
    unless cond.width == 1 && yes.width == no.width do throw "invalid select operands"

def Term.successors : Term → List Nat
  | .br dst => [dst]
  | .condBr _ yes no => [yes, no]
  | _ => []

/-- Validate the executable profile before running or emitting an imported
program. SSA versions and machine-specific operand checks belong to import. -/
def Program.validate (p : Program) : Except String Unit := do
  for fn in p.functions do
    let labels := fn.blocks.toList.map (·.label)
    unless !labels.isEmpty && labels.eraseDups == labels do throw "missing or duplicate block"
    unless fn.params.eraseDups == fn.params && fn.params.all (· < fn.locals) do
      throw "invalid parameter slots"
    let checkExpr := Expr.validate fn.locals
    let checkCall (id : Nat) (argv : List Expr) : Except String Unit := do
      let some callee := p.functions[id]? | throw "unknown callee"
      unless argv.length == callee.params.length do throw "wrong argument count"
      argv.forM checkExpr
    let checkMem (width : Nat) (addr : Expr) : Except String Unit := do
      checkExpr addr
      unless addr.width == 64 && 0 < width && width <= 8 do throw "invalid memory operand"
    for b in fn.blocks do
      let preds := fn.blocks.toList.filterMap fun other =>
        if other.term.successors.contains b.label then some other.label else none
      let dests := b.phis.map (·.dst)
      unless dests.eraseDups == dests && dests.all (· < fn.locals) do throw "invalid phi destinations"
      if b.label == fn.blocks[0]!.label && !b.phis.isEmpty then throw "entry phi"
      for phi in b.phis do
        unless phi.incoming.length == preds.length &&
            preds.all (fun pred => phi.incoming.any (·.1 == pred)) &&
            phi.incoming.all (·.2 < fn.locals) do
          throw "invalid phi operands"
      for stmt in b.body do
        match stmt with
        | .assign dst value =>
          unless dst < fn.locals do throw "invalid assignment destination"
          checkExpr value
        | .load dst width _ addr =>
          unless dst < fn.locals do throw "invalid load destination"
          checkMem width addr
        | .store width _ addr value =>
          checkMem width addr
          checkExpr value
          unless value.width == 8 * width do throw "store payload width mismatch"
        | .call dst target args =>
          unless dst < fn.locals do throw "invalid call destination"
          checkCall target args
      unless b.term.successors.all (labels.contains ·) do throw "unknown successor"
      match b.term with
      | .condBr cond _ _ =>
        checkExpr cond
        unless cond.width == 1 do throw "nonboolean branch condition"
      | .ret value => checkExpr value
      | .tailCall target args => checkCall target args
      | .br _ | .trap => pure ()

structure MemRegion where
  base : UInt64
  size : Nat
  deriving BEq, Repr, Inhabited

def MemRegion.contains (r : MemRegion) (addr : UInt64) (width : Nat) : Bool :=
  addr >= r.base && (addr - r.base).toNat + width <= r.size

structure MemoryLayout where
  buffer : MemRegion
  result : MemRegion
  scratch : MemRegion
  deriving BEq, Repr, Inhabited

def MemoryLayout.regions (l : MemoryLayout) : List MemRegion :=
  [l.buffer, l.result, l.scratch]

def MemoryLayout.valid (l : MemoryLayout) : Bool :=
  l.regions.all (fun r => r.size > 0 && r.base.toNat + r.size <= 2^64) &&
  (l.regions.zipIdx).all fun (r, i) =>
    (l.regions.drop (i + 1)).all fun s =>
      r.base.toNat + r.size <= s.base.toNat || s.base.toNat + s.size <= r.base.toNat

inductive MemOp where
  | load | store
  deriving BEq, Repr, Inhabited

inductive Phase where
  | encode | decode | measure
  deriving BEq, Repr, Inhabited

def Phase.code : Phase → UInt64
  | .encode => 0 | .decode => 1 | .measure => 2

def MemOp.code : MemOp → UInt64
  | .load => 0 | .store => 1

structure MemEvent where
  phase : Phase
  op : MemOp
  addr : UInt64
  width : Nat
  value : UInt64
  deriving BEq, Repr, Inhabited

structure Observation where
  bufWriteCount : Nat
  bufWriteMinOffset : Nat
  bufWriteMaxOffset : Nat
  bufWriteOobCount : Nat
  exactCoverage : Bool
  scratchInBounds : Bool
  deriving BEq, Repr, Inhabited

structure VarintRunResult where
  trapped : Bool := false
  putRet : UInt64 := 0
  getRet : UInt64 := 0
  lenRet : UInt64 := 0
  decoded : UInt64 := 0
  encoded : Array UInt8 := #[]
  trace : Array MemEvent := #[]
  observation : Observation := ⟨0, 0, 0, 0, false, false⟩
  deriving BEq, Repr, Inhabited

/-- An invocation adapter binds function IDs and the incoming frame address.
The interpreter and emitters treat all parameters as ordinary scalar slots. -/
structure VarintABI where
  put : Nat
  helper : Nat
  get : Nat
  length : Nat
  frame : UInt64
  deriving Inhabited, Repr

def mask (width : Nat) (word : UInt64) : UInt64 :=
  word &&& (2^width - 1).toUInt64

def signExtend (width : Nat) (value : UInt64) : UInt64 :=
  if value.toNat.testBit (width - 1) then value ||| ~~~(mask width (~~~0)) else value

def shift (op : Binary) (width : Nat) (a b : UInt64) : UInt64 :=
  if b.toNat >= width then
    if op == .ashr && a.toNat.testBit (width - 1) then mask width (~~~0) else 0
  else match op with
    | .shl => mask width (a <<< b)
    | .ashr => mask width ((signExtend width a).toInt64 >>> b.toInt64).toUInt64
    | _ => a >>> b

def truth (b : Bool) : UInt64 := if b then 1 else 0

def evalBinary (op : Binary) (width : Nat) (a b : UInt64) : UInt64 :=
  let sa := (signExtend width a).toInt64
  let sb := (signExtend width b).toInt64
  match op with
  | .add => mask width (a + b)
  | .sub => mask width (a - b)
  | .and => a &&& b
  | .or => a ||| b
  | .xor => a ^^^ b
  | .shl | .lshr | .ashr => shift op width a b
  | .eq => truth (a == b)
  | .ne => truth (a != b)
  | .ult => truth (a < b)
  | .ule => truth (a <= b)
  | .ugt => truth (a > b)
  | .uge => truth (a >= b)
  | .slt => truth (sa < sb)
  | .sle => truth (sa <= sb)
  | .sgt => truth (sa > sb)
  | .sge => truth (sa >= sb)

def eval (vars : Array (Option UInt64)) : Expr → Except String UInt64
  | .literal width word => pure (mask width word)
  | .var width slot => do
    let some (some value) := vars[slot]? | throw s!"read of undefined local {slot}"
    return mask width value
  | .unary .not arg => return mask arg.width (~~~(← eval vars arg))
  | .binary op lhs rhs => return evalBinary op lhs.width (← eval vars lhs) (← eval vars rhs)
  | .cast kind width arg => do
    let value ← eval vars arg
    return mask width (if kind == .sext then signExtend arg.width value else value)
  | .select cond yes no => do
    if (← eval vars cond) != 0 then eval vars yes else eval vars no

def byteShift (endian : Endian) (width offset : Nat) : Nat :=
  (match endian with | .little => offset | .big => width - 1 - offset) * 8

def byteAt (endian : Endian) (width offset : Nat) (value : UInt64) : UInt8 :=
  (value >>> (byteShift endian width offset).toUInt64).toUInt8

abbrev Memory := Std.HashMap UInt64 UInt8

def loadBytes (memory : Memory) (addr : UInt64) (width : Nat) (endian : Endian) :
    Except String UInt64 := do
  let mut word := 0
  for i in [:width] do
    let address := addr + i.toUInt64
    let some byte := memory[address]? | throw s!"uninitialized byte at {address}"
    word := word ||| (byte.toUInt64 <<< (byteShift endian width i).toUInt64)
  return word

def storeBytes (memory : Memory) (addr : UInt64) (width : Nat) (endian : Endian)
    (value : UInt64) : Memory :=
  (List.range width).foldl (fun m i => m.insert (addr + i.toUInt64) (byteAt endian width i value)) memory

structure State where
  memory : Memory := {}
  trace : Array MemEvent := #[]
  deriving Inhabited

def checkAccess (layout : MemoryLayout) (addr : UInt64) (width : Nat) :
    Except String Unit := do
  unless width > 0 && width <= 8 && layout.regions.any (·.contains addr width) do
    throw s!"out-of-bounds access at {addr} width {width}"

structure Frame where
  func : Function
  pc : Nat
  prev : Option Nat
  index : Nat
  vars : Array (Option UInt64)
  deriving Inhabited

def entry (p : Program) (id : Nat) (args : List UInt64) : Except String Frame := do
  let some fn := p.functions[id]? | throw s!"unknown function {id}"
  let some first := fn.blocks[0]? | throw "function has no entry block"
  unless fn.params.length == args.length do throw "wrong argument count"
  let vars := (fn.params.zip args).foldl (fun a (i, x) => a.set! i (some x))
    (Array.replicate fn.locals none)
  return ⟨fn, first.label, none, 0, vars⟩

def phiValues (frame : Frame) (block : Block) :
    Except String (Array (Option UInt64)) := do
  let mut vars := frame.vars
  for phi in block.phis do
    let some pred := frame.prev | throw "entry phi"
    let some (_, slot) := phi.incoming.find? (·.1 == pred) | throw "missing phi edge"
    vars := vars.set! phi.dst frame.vars[slot]!
  return vars

/-- Execute an invocation with an explicit instruction budget. Calls start with
fresh local slots. A tail call retains the caller's return continuation. -/
def run (p : Program) (layout : MemoryLayout) (phase : Phase) (id : Nat)
    (args : List UInt64) (initial : State := {}) (fuel : Nat := 4096) :
    Except String (UInt64 × State) := do
  unless layout.valid do throw "invalid memory layout"
  let mut frame ← entry p id args
  let mut stack : List (Frame × Nat) := []
  let mut state := initial
  for _ in [:fuel] do
    let some block := frame.func.blocks.find? (·.label == frame.pc) | throw "missing block"
    if frame.index == 0 then
      frame := {frame with vars := ← phiValues frame block}
    let value := eval frame.vars
    if let some stmt := block.body[frame.index]? then
      frame := {frame with index := frame.index + 1}
      match stmt with
      | .assign dst expr =>
        frame := {frame with vars := frame.vars.set! dst (some (← value expr))}
      | .load dst width endian expr =>
        let addr ← value expr
        checkAccess layout addr width
        let word ← loadBytes state.memory addr width endian
        state := {state with trace := state.trace.push ⟨phase, .load, addr, width, word⟩}
        frame := {frame with vars := frame.vars.set! dst (some word)}
      | .store width endian address expr =>
        let addr ← value address
        checkAccess layout addr width
        let word := mask (8 * width) (← value expr)
        state := ⟨storeBytes state.memory addr width endian word,
          state.trace.push ⟨phase, .store, addr, width, word⟩⟩
      | .call dst target argv =>
        stack := (frame, dst) :: stack
        frame ← entry p target (← argv.mapM value)
    else
      let jump (pc : Nat) : Frame := {frame with pc, prev := some frame.pc, index := 0}
      match block.term with
      | .br pc => frame := jump pc
      | .condBr cond yes no => frame := jump (if (← value cond) != 0 then yes else no)
      | .tailCall target argv => frame ← entry p target (← argv.mapM value)
      | .trap => throw "explicit trap"
      | .ret expr =>
        let word ← value expr
        match stack with
        | [] => return (word, state)
        | (caller, slot) :: rest =>
          stack := rest
          frame := {caller with vars := caller.vars.set! slot (some word)}
  throw "instruction budget exhausted"

def observe (layout : MemoryLayout) (count : Nat) (trace : Array MemEvent) : Observation := Id.run do
  let mut addresses : Array Nat := #[]
  let mut oob := 0
  let mut scratch := true
  for event in trace do
    if event.phase == .encode && event.op == .store then
      if layout.buffer.contains event.addr event.width then
        for i in [:event.width] do
          addresses := addresses.push ((event.addr - layout.buffer.base).toNat + i)
      else if !layout.scratch.contains event.addr event.width then
        oob := oob + event.width
    if event.phase == .encode && (event.op == .load || !layout.buffer.contains event.addr event.width) then
      scratch := scratch && layout.scratch.contains event.addr event.width
  let min := addresses.foldl Nat.min (addresses[0]?.getD 0)
  let max := addresses.foldl Nat.max 0
  return ⟨addresses.size, min, max, oob,
    addresses.size == count && (List.range count).all (addresses.contains ·), scratch⟩

def invocations (abi : VarintABI) (layout : MemoryLayout) (word : UInt64) (direct : Bool) :
    List (Phase × Nat × List UInt64) :=
  [(.encode, if direct then abi.helper else abi.put, [layout.buffer.base, word, abi.frame]),
   (.decode, abi.get, [layout.buffer.base, layout.result.base, abi.frame]),
   (.measure, abi.length, [word, abi.frame])]

def runVarint (p : Program) (layout : MemoryLayout) (abi : VarintABI) (word : UInt64)
    (direct : Bool := false) : Except String VarintRunResult := do
  let mut state : State := {}
  let mut results := #[]
  for (phase, id, args) in invocations abi layout word direct do
    let (value, next) ← run p layout phase id args state
    results := results.push value
    state := next
  let count := results[0]!
  unless count.toNat <= layout.buffer.size do throw "result exceeds buffer"
  let encoded ← (List.range count.toNat).toArray.mapM fun i =>
    match state.memory[layout.buffer.base + i.toUInt64]? with
    | some byte => pure byte
    | none => throw "encoder left an unwritten output byte"
  let decoded ← loadBytes state.memory layout.result.base 8 .little
  return {
    putRet := count, getRet := results[1]!, lenRet := results[2]!, decoded, encoded,
    trace := state.trace, observation := observe layout count.toNat state.trace }

end Silmaril.Machine.BNIL
