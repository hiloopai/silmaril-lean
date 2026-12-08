module

public import Silmaril.Machine.BNIL.Defs

@[expose] public section

namespace Silmaril.Machine.BNIL.SailIR

inductive WordOp where
  | add | sub | and | or | xor
  deriving Inhabited, Repr

inductive Compare where
  | eq | ne | ult | ule | ugt | uge | slt | sle | sgt | sge
  deriving Inhabited, Repr

inductive Shift where
  | shl | lshr | ashr
  deriving Inhabited, Repr

inductive SailExpr where
  | literal (value : UInt64)
  | readLocal (slot : Nat)
  | notVec (arg : SailExpr)
  | mask (width : Nat) (arg : SailExpr)
  | sext (width : Nat) (arg : SailExpr)
  | word (op : WordOp) (lhs rhs : SailExpr)
  | compare (op : Compare) (width : Nat) (lhs rhs : SailExpr)
  | letShift (op : Shift) (width : Nat) (arg count : SailExpr)
  | ite (cond yes no : SailExpr)
  deriving Inhabited, Repr

inductive SailStmt where
  | assignLocal (dst : Nat) (value : SailExpr)
  | memLoad (dst width : Nat) (endian : Endian) (addr : SailExpr)
  | memStore (width : Nat) (endian : Endian) (addr value : SailExpr)
  | call (dst target : Nat) (args : List SailExpr)
  deriving Inhabited, Repr

inductive SailTerm where
  | goto (dst : Nat)
  | condGoto (cond : SailExpr) (yes no : Nat)
  | ret (value : SailExpr)
  | tailCall (target : Nat) (args : List SailExpr)
  | trap
  deriving Inhabited, Repr

structure SailPhi where
  dst : Nat
  incoming : List (Int × Nat)
  deriving Inhabited, Repr

structure SailBlock where
  label : Nat
  phis : List SailPhi
  body : List SailStmt
  term : SailTerm
  deriving Inhabited, Repr

structure SailFn where
  params : List Nat
  locals : Nat
  blocks : Array SailBlock
  deriving Inhabited, Repr

structure SailProgram where
  functions : Array SailFn
  deriving Inhabited, Repr

def readLocal (vals : Array UInt64) (inits : Array Bool) (slot : Nat) :
    Except String UInt64 :=
  match (if inits[slot]? == some true then vals[slot]? else none) with
  | some value => .ok value
  | none => .error s!"read of undefined local {slot}"

def wordOp (op : WordOp) (a b : UInt64) : UInt64 :=
  match op with
  | .add => a + b
  | .sub => a - b
  | .and => a &&& b
  | .or => a ||| b
  | .xor => a ^^^ b

def compare (op : Compare) (width : Nat) (a b : UInt64) : UInt64 :=
  let sa := (signExtend width a).toInt64
  let sb := (signExtend width b).toInt64
  truth (match op with
    | .eq => a == b
    | .ne => a != b
    | .ult => a < b
    | .ule => a <= b
    | .ugt => a > b
    | .uge => a >= b
    | .slt => sa < sb
    | .sle => sa <= sb
    | .sgt => sa > sb
    | .sge => sa >= sb)

def shift (op : Shift) (width : Nat) (arg count : UInt64) : UInt64 :=
  if count.toNat >= width then
    match op with
    | .ashr => if arg.toNat.testBit (width - 1) then mask width (~~~0) else 0
    | .shl | .lshr => 0
  else
    match op with
    | .shl => mask width (arg <<< count)
    | .lshr => arg >>> count
    | .ashr => mask width ((signExtend width arg).toInt64 >>> count.toInt64).toUInt64

def evalExpr (vals : Array UInt64) (inits : Array Bool) : SailExpr → Except String UInt64
  | .literal value => pure value
  | .readLocal slot => readLocal vals inits slot
  | .notVec arg => return ~~~(← evalExpr vals inits arg)
  | .mask width arg => return mask width (← evalExpr vals inits arg)
  | .sext width arg => return signExtend width (← evalExpr vals inits arg)
  | .word op lhs rhs => return wordOp op (← evalExpr vals inits lhs) (← evalExpr vals inits rhs)
  | .compare op width lhs rhs =>
    return compare op width (← evalExpr vals inits lhs) (← evalExpr vals inits rhs)
  | .letShift op width arg count =>
    return shift op width (← evalExpr vals inits arg) (← evalExpr vals inits count)
  | .ite cond yes no => do
    if (← evalExpr vals inits cond) != 0 then evalExpr vals inits yes else evalExpr vals inits no

structure SailState where
  memory : Array UInt8
  byteInit : Array Bool
  trace : Array MemEvent := #[]
  deriving Inhabited, Repr

def SailState.empty (layout : MemoryLayout) : SailState :=
  ⟨Array.replicate layout.totalSize 0, Array.replicate layout.totalSize false, #[]⟩

def SailState.byte? (s : SailState) (i : Nat) : Option UInt8 :=
  if s.byteInit[i]? == some true then s.memory[i]? else none

def SailState.snapshot (s : SailState) : Array (Option UInt8) :=
  (Array.range s.memory.size).map s.byte?

/-- The offset is the sum of the sizes of the preceding regions. The bounds
    comparison uses natural integers, as does Sail's `unsigned(addr)`. -/
def regionIndex (address width : Nat) : List MemRegion → Nat → Option Nat
  | [], _ => none
  | r :: rs, offset =>
    if r.base.toNat <= address && address + width <= r.base.toNat + r.size then
      some (address - r.base.toNat + offset)
    else regionIndex address width rs (offset + r.size)

def memoryIndex (layout : MemoryLayout) (addr : UInt64) (width : Nat) : Except String Nat :=
  if width > 0 && width <= 8 then
    match regionIndex addr.toNat width layout.regions 0 with
    | some i => .ok i
    | none => .error s!"out-of-bounds access at {addr} width {width}"
  else .error s!"out-of-bounds access at {addr} width {width}"

def rawLoad (s : SailState) (index : Nat) (addr : UInt64) (width : Nat) (endian : Endian) :
    Except String UInt64 := do
  let mut word := 0
  for offset in [:width] do
    let some b := s.byte? (index + offset) |
      throw s!"uninitialized byte at {addr + offset.toUInt64}"
    word := word ||| (b.toUInt64 <<< (byteShift endian width offset).toUInt64)
  return word

def memLoad (layout : MemoryLayout) (tag : UInt64) (s : SailState) (addr : UInt64)
    (width : Nat) (endian : Endian) : Except String (UInt64 × SailState) := do
  let index ← memoryIndex layout addr width
  let word ← rawLoad s index addr width endian
  return (word, { s with trace := s.trace.push ⟨tag, .load, addr, width, word⟩ })

def SailState.writeByte (s : SailState) (i : Nat) (value : UInt8) : SailState :=
  { s with memory := s.memory.set! i value, byteInit := s.byteInit.set! i true }

def memStoreAt (s : SailState) (tag : UInt64) (index : Nat) (addr : UInt64)
    (width : Nat) (endian : Endian) (word : UInt64) : Except String SailState := do
  let mut s := s
  for offset in [:width] do
    s := s.writeByte (index + offset) (byteAt endian width offset word)
  return { s with trace := s.trace.push ⟨tag, .store, addr, width, word⟩ }

def memStore (layout : MemoryLayout) (tag : UInt64) (s : SailState) (addr : UInt64)
    (width : Nat) (endian : Endian) (word : UInt64) : Except String SailState := do
  let index ← memoryIndex layout addr width
  memStoreAt s tag index addr width endian word

structure Locals where
  vals : Array UInt64
  inits : Array Bool
  deriving Inhabited

def Locals.write (locals : Locals) (slot : Nat) (value : UInt64) (init : Bool) : Locals :=
  ⟨locals.vals.set! slot value, locals.inits.set! slot init⟩

def Locals.empty (size : Nat) : Locals :=
  ⟨Array.replicate size 0, Array.replicate size false⟩

def readPhi (locals : Locals) (prev : Int) (phi : SailPhi) :
    Except String (Nat × UInt64 × Bool) := do
  if prev == -1 then throw "entry phi"
  let some (_, src) := phi.incoming.find? (·.1 == prev) | throw "missing phi edge"
  return (phi.dst, locals.vals[src]!, locals.inits[src]!)

def execPhi (locals : Locals) (prev : Int) (phis : List SailPhi) : Except String Locals := do
  let copies ← phis.mapM (readPhi locals prev)
  return copies.foldl (fun slots (dst, value, init) => slots.write dst value init) locals

structure SailFrame where
  fn : SailFn
  pc : Int
  prev : Int
  index : Nat
  locals : Locals
  deriving Inhabited

def entry (p : SailProgram) (id : Nat) (args : List UInt64) : Except String SailFrame := do
  let some fn := p.functions[id]? | throw s!"unknown function {id}"
  let some first := fn.blocks[0]? | throw "function has no entry block"
  unless fn.params.length == args.length do throw "wrong argument count"
  let locals := (fn.params.zip args).foldl (fun a (i, x) => a.write i x true) (.empty fn.locals)
  return ⟨fn, first.label, -1, 0, locals⟩

/-- Execute the rendered `while pc != -1` dispatch loop at statement granularity.
    The instruction cursor resumes in the same block after a call. A normal
    return pops its suspended frame and a tail call replaces the current frame.
    Leaving the outermost frame ends dispatch, the effect of setting `pc = -1`
    in the rendered function. Each statement and terminator consumes one unit
    from the invocation's shared budget and phi copies are free. -/
def exec (p : SailProgram) (layout : MemoryLayout) (tag : UInt64) (id : Nat)
    (args : List UInt64) (initial : SailState := .empty layout) (fuel : Nat := 100000) :
    Except String (UInt64 × SailState) := do
  unless layout.valid do throw "invalid memory layout"
  let mut frame ← entry p id args
  let mut stack : List (SailFrame × Nat) := []
  let mut state := initial
  for _ in [:fuel] do
    let some block := frame.fn.blocks.find? (fun b => (b.label : Int) == frame.pc) |
      throw "missing block"
    if frame.index == 0 then
      frame := { frame with locals := ← execPhi frame.locals frame.prev block.phis }
    let value := evalExpr frame.locals.vals frame.locals.inits
    if let some stmt := block.body[frame.index]? then
      frame := { frame with index := frame.index + 1 }
      match stmt with
      | .assignLocal dst expr =>
        frame := { frame with locals := frame.locals.write dst (← value expr) true }
      | .memLoad dst width endian expr =>
        let addr ← value expr
        let (word, next) ← memLoad layout tag state addr width endian
        state := next
        frame := { frame with locals := frame.locals.write dst word true }
      | .memStore width endian address expr =>
        let addr ← value address
        -- Check the address before evaluating the payload, just as the renderer does.
        let index ← memoryIndex layout addr width
        state ← memStoreAt state tag index addr width endian (← value expr)
      | .call dst target argv =>
        stack := (frame, dst) :: stack
        frame ← entry p target (← argv.mapM value)
    else
      let jump (pc : Nat) : SailFrame := { frame with pc, prev := frame.pc, index := 0 }
      match block.term with
      | .goto pc => frame := jump pc
      | .condGoto cond yes no => frame := jump (if (← value cond) != 0 then yes else no)
      | .tailCall target argv => frame ← entry p target (← argv.mapM value)
      | .trap => throw "explicit trap"
      | .ret expr =>
        let word ← value expr
        match stack with
        | [] => return (word, state)
        | (caller, slot) :: rest =>
          stack := rest
          frame := { caller with locals := caller.locals.write slot word true }
  throw "instruction budget exhausted"

structure SailRunResult where
  returns : Array UInt64
  state : SailState
  deriving Inhabited, Repr

def execInvocations (p : SailProgram) (layout : MemoryLayout) (calls : List Invocation)
    (initial : SailState := .empty layout) (fuel : Nat := 100000) : Except String SailRunResult := do
  unless layout.valid do throw "invalid memory layout"
  let mut state := initial
  let mut returns := #[]
  for invocation in calls do
    let (value, next) ← exec p layout invocation.tag invocation.target invocation.args state fuel
    returns := returns.push value
    state := next
  return ⟨returns, state⟩

/-- Successful trial observations reported by the CSV harness.
    An unwritten byte is distinct from a written zero. -/
structure TrialObservation where
  returns : Array UInt64
  trace : Array MemEvent
  snapshot : List (Option UInt8)
  deriving Inhabited, Repr, BEq

def SailRunResult.observe (r : SailRunResult) : TrialObservation :=
  ⟨r.returns, r.state.trace, r.state.snapshot.toList⟩

/-- Each trial gets a fresh memory and trace. Stop at the first error, as in
    the harness. The error result carries no partial output. -/
def execTrials (p : SailProgram) (layout : MemoryLayout) (trials : List (List Invocation))
    (fuel : Nat := 100000) : Except String (List TrialObservation) :=
  trials.mapM fun calls =>
    (execInvocations p layout calls (.empty layout) fuel).map SailRunResult.observe

end Silmaril.Machine.BNIL.SailIR
