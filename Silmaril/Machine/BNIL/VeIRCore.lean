module

public import Silmaril.Machine.BNIL.Defs

@[expose] public section

namespace Silmaril.Machine.BNIL.VeIRCore

/-- The integer types used by the projection. `bits` is the LLVM width. -/
structure Width where
  bits : Nat
  positive : 0 < bits
  bounded : bits ≤ 64
  deriving DecidableEq, Repr

instance : Inhabited Width := ⟨⟨64, by decide, by decide⟩⟩

def Width.checked (bits : Nat) : Except String Width :=
  if positive : 0 < bits then
    if bounded : bits ≤ 64 then .ok ⟨bits, positive, bounded⟩
    else .error "invalid LLVM integer width"
  else .error "invalid LLVM integer width"

def w1 : Width := ⟨1, by decide, by decide⟩
def w8 : Width := ⟨8, by decide, by decide⟩
def w64 : Width := ⟨64, by decide, by decide⟩

inductive Ty where
  | int (width : Width)
  | ptr
  deriving DecidableEq, Repr, Inhabited

/-- All memory operands used by this profile have alignment one. -/
inductive Element where
  | i8 | i64
  deriving DecidableEq, Repr, Inhabited

def Element.width : Element → Width
  | .i8 => w8
  | .i64 => w64

def Element.ty (elem : Element) : Ty := .int elem.width

inductive Buffer where
  | arena | localInit | trace | byteInit | region (index : Nat)
  deriving BEq, Hashable, DecidableEq, Repr, Inhabited

structure Ref where
  name : String
  ty : Ty
  deriving DecidableEq, Repr, Inhabited

inductive BinOp where
  | add | sub | mul | and | or | xor | shl | lshr | ashr
  deriving DecidableEq, Repr, Inhabited

def BinOp.isShift : BinOp → Bool
  | .shl | .lshr | .ashr => true
  | _ => false

inductive Pred where
  | eq | ne | slt | sle | sgt | sge | ult | ule | ugt | uge
  deriving DecidableEq, Repr, Inhabited

def Pred.code : Pred → Nat
  | .eq => 0 | .ne => 1 | .slt => 2 | .sle => 3 | .sgt => 4 | .sge => 5
  | .ult => 6 | .ule => 7 | .ugt => 8 | .uge => 9

inductive Op where
  | const (width : Width) (value : UInt64)
  | binop (op : BinOp) (width : Width) (lhs rhs : Ref)
  | icmp (pred : Pred) (width : Width) (lhs rhs : Ref)
  | trunc (src dst : Width) (arg : Ref)
  | zext (src dst : Width) (arg : Ref)
  | sext (src dst : Width) (arg : Ref)
  | select (cond yes no : Ref) (width : Width)
  | alloca (buffer : Buffer) (elem : Element) (count : Ref)
  | gepConst (elem : Element) (base : Ref) (index : Nat)
  | gepDyn (elem : Element) (base index : Ref)
  | load (elem : Element) (ptr : Ref)
  deriving Repr, Inhabited

def Op.resultType : Op → Ty
  | .const w _ | .binop _ w _ _ | .select _ _ _ w => .int w
  | .icmp .. => .int w1
  | .trunc _ w _ | .zext _ w _ | .sext _ w _ => .int w
  | .alloca .. | .gepConst .. | .gepDyn .. => .ptr
  | .load elem _ => elem.ty

inductive Instruction where
  | bind (name : String) (op : Op)
  | store (elem : Element) (value ptr : Ref)
  deriving Repr, Inhabited

structure Edge where
  target : String
  args : List Ref := []
  deriving Repr, Inhabited

inductive Terminator where
  | br (edge : Edge)
  | condBr (cond : Ref) (yes no : Edge)
  | ret (values : List Ref)
  deriving Repr, Inhabited

structure Block where
  label : String
  args : List Ref := []
  body : Array Instruction := #[]
  term : Terminator
  deriving Repr, Inhabited

/-- Block arguments and instruction results share a single SSA namespace. -/
def Block.definitions (block : Block) : List String :=
  block.args.map (·.name) ++ block.body.toList.filterMap fun
    | .bind name _ => some name
    | .store .. => none

def insertDefinition (seen : Std.HashSet String) (name : String) : Except String (Std.HashSet String) :=
  if name ∈ seen then .error s!"duplicate VeIR SSA definition {name}"
  else .ok (seen.insert name)

def checkDefinitions (blocks : Array Block) : Except String (Std.HashSet String) :=
  (blocks.toList.flatMap Block.definitions).foldlM insertDefinition {}

structure VeIRModule where
  /-- The first block is the entry block, as in the printed region. -/
  blocks : Array Block
  returnCount : Nat
  deriving Repr, Inhabited

/-- A pointer keeps the allocation identity and its element offset. The
    projection uses the element type of the allocation for each GEP and access. -/
structure Pointer where
  buffer : Buffer
  offset : Int
  deriving Repr, Inhabited

inductive Value where
  | int (width : Width) (value : UInt64)
  | ptr (pointer : Pointer)
  deriving Repr, Inhabited

def Value.ty : Value → Ty
  | .int width _ => .int width
  | .ptr _ => .ptr

structure Allocation where
  elem : Element
  size : Nat
  cells : Std.HashMap Nat UInt64 := {}
  deriving Inhabited

structure State where
  values : Std.HashMap String Value := {}
  memory : Std.HashMap Buffer Allocation := {}
  deriving Inhabited

def State.lookup (s : State) (ref : Ref) : Except String Value := do
  let some value := s.values[ref.name]? | throw s!"LLVM UB: undefined SSA name {ref.name}"
  unless value.ty = ref.ty do throw s!"LLVM UB: mistyped SSA reference {ref.name}"
  return value

def State.integer (s : State) (w : Width) (ref : Ref) : Except String UInt64 := do
  let .int width value ← s.lookup ref | throw "LLVM UB: expected integer operand"
  unless width = w do throw "LLVM UB: integer operand width mismatch"
  return value

def State.pointer (s : State) (ref : Ref) : Except String Pointer := do
  let .ptr value ← s.lookup ref | throw "LLVM UB: expected pointer operand"
  return value

/-- The shift check is performed on the canonical LLVM operand, before the
    operation. In particular, a width-sized count is an error at every width. -/
def evalBin (op : BinOp) (w : Width) (a b : UInt64) : Except String UInt64 :=
  if op.isShift && b.toNat ≥ w.bits then .error "LLVM shift UB"
  else .ok (match op with
    | .add => mask w.bits (a + b)
    | .sub => mask w.bits (a - b)
    | .mul => mask w.bits (a * b)
    | .and => a &&& b
    | .or => a ||| b
    | .xor => a ^^^ b
    | .shl => mask w.bits (a <<< b)
    | .lshr => a >>> b
    | .ashr => mask w.bits ((signExtend w.bits a).toInt64 >>> b.toInt64).toUInt64)

def evalPred (pred : Pred) (w : Width) (a b : UInt64) : Bool :=
  let sa := (signExtend w.bits a).toInt64
  let sb := (signExtend w.bits b).toInt64
  match pred with
  | .eq => a == b | .ne => a != b
  | .slt => sa < sb | .sle => sa ≤ sb | .sgt => sa > sb | .sge => sa ≥ sb
  | .ult => a < b | .ule => a ≤ b | .ugt => a > b | .uge => a ≥ b

def allocation (s : State) (p : Pointer) (elem : Element) : Except String Allocation := do
  let some alloc := s.memory[p.buffer]? | throw "LLVM UB: unknown allocation"
  unless alloc.elem = elem do throw "LLVM UB: allocation element type mismatch"
  return alloc

def checkedAccess (s : State) (p : Pointer) (elem : Element) : Except String Allocation := do
  let alloc ← allocation s p elem
  unless p.offset ≥ 0 && p.offset.toNat < alloc.size do throw "LLVM UB: out-of-bounds allocation access"
  return alloc

def evalOp (s : State) : Op → Except String (Value × State)
  | .const w v => return (.int w (mask w.bits v), s)
  | .binop op w lhs rhs => do
    let a ← s.integer w lhs
    let b ← s.integer w rhs
    return (.int w (← evalBin op w a b), s)
  | .icmp pred w lhs rhs => do
    let a ← s.integer w lhs
    let b ← s.integer w rhs
    return (.int w1 (truth (evalPred pred w a b)), s)
  | .trunc src dst arg => do
    unless dst.bits < src.bits do throw "LLVM UB: invalid truncation"
    return (.int dst (mask dst.bits (← s.integer src arg)), s)
  | .zext src dst arg => do
    unless src.bits < dst.bits do throw "LLVM UB: invalid zero extension"
    return (.int dst (← s.integer src arg), s)
  | .sext src dst arg => do
    unless src.bits < dst.bits do throw "LLVM UB: invalid sign extension"
    return (.int dst (mask dst.bits (signExtend src.bits (← s.integer src arg))), s)
  | .select cond yes no w => do
    let bit ← s.integer w1 cond
    let a ← s.integer w yes
    let b ← s.integer w no
    return (.int w (if bit != 0 then a else b), s)
  | .alloca buffer elem count => do
    let n ← s.integer w64 count
    if s.memory.contains buffer then throw "LLVM UB: repeated allocation tag in entry"
    return (.ptr ⟨buffer, 0⟩, {s with memory := s.memory.insert buffer ⟨elem, n.toNat, {}⟩})
  | .gepConst elem base idx => do
    unless idx < 2^31 do throw "LLVM UB: invalid i32 GEP index"
    let p ← s.pointer base
    let _ ← allocation s p elem
    return (.ptr {p with offset := p.offset + Int.ofNat idx}, s)
  | .gepDyn elem base idx => do
    let p ← s.pointer base
    let i ← s.integer w64 idx
    let _ ← allocation s p elem
    return (.ptr {p with offset := p.offset + i.toInt64.toInt}, s)
  | .load elem ptr => do
    let p ← s.pointer ptr
    let alloc ← checkedAccess s p elem
    let some v := alloc.cells[p.offset.toNat]? | throw "LLVM UB: uninitialized allocation element"
    return (.int elem.width v, s)

def execInstruction (s : State) : Instruction → Except String State
  | .bind name op => do
    let (v, next) ← evalOp s op
    return {next with values := next.values.insert name v}
  | .store elem value ptr => do
    let v ← s.integer elem.width value
    let p ← s.pointer ptr
    let alloc ← checkedAccess s p elem
    let alloc := {alloc with cells := alloc.cells.insert p.offset.toNat v}
    return {s with memory := s.memory.insert p.buffer alloc}

abbrev Blocks := Std.HashMap String Block

def insertBlock (blocks : Blocks) (block : Block) : Except String Blocks := do
  if blocks.contains block.label then throw s!"LLVM UB: duplicate block {block.label}"
  return blocks.insert block.label block

def buildBlockMap (blocks : Array Block) : Except String Blocks :=
  blocks.toList.foldlM insertBlock {}

structure Frame where
  block : Block
  index : Nat := 0
  state : State := {}
  deriving Inhabited

/-- Resolve and evaluate the complete edge argument list before assigning any
    target arguments, including on a loop back to the current block. -/
def transfer (blocks : Blocks) (s : State) (edge : Edge) : Except String Frame := do
  let some target := blocks[edge.target]? | throw s!"LLVM UB: undefined block {edge.target}"
  let args ← edge.args.mapM s.lookup
  unless args.length == target.args.length do throw "LLVM UB: block arity mismatch"
  let mut values := s.values
  for (arg, value) in target.args.zip args do
    unless arg.ty = value.ty do throw "LLVM UB: block argument type mismatch"
    values := values.insert arg.name value
  return {block := target, state := {s with values}}

inductive Step where
  | next (frame : Frame)
  | done (wire : List UInt64)

def step (blocks : Blocks) (returns : Nat) (frame : Frame) : Except String Step := do
  if let some instr := frame.block.body[frame.index]? then
    return .next {frame with index := frame.index + 1, state := ← execInstruction frame.state instr}
  else
    match frame.block.term with
    | .br edge => return .next (← transfer blocks frame.state edge)
    | .condBr cond yes no =>
      let bit ← frame.state.integer w1 cond
      return .next (← transfer blocks frame.state (if bit != 0 then yes else no))
    | .ret refs =>
      unless refs.length == returns do throw "LLVM UB: return arity mismatch"
      return .done (← refs.mapM (frame.state.integer w64))

def execFrom (blocks : Blocks) (returns : Nat) : Nat → Frame → Except String (List UInt64)
  | 0, _ => .error "VeIR instruction budget exhausted"
  | fuel + 1, frame => do
    match ← step blocks returns frame with
    | .next next => execFrom blocks returns fuel next
    | .done wire => return wire

/-- Interpret the SSA CFG with one unit of fuel per operation or terminator.
    An LLVM error is distinct from successful return of an application trap
    wire. The SSA environment carries values across edges, as required by
    dominating definitions. MLIR dominance checking is separate from execution. -/
def exec (m : VeIRModule) (fuel : Nat) : Except String (List UInt64) := do
  let blocks ← buildBlockMap m.blocks
  let some entry := m.blocks[0]? | throw "LLVM UB: missing entry block"
  let frame ← transfer blocks {} ⟨entry.label, []⟩
  execFrom blocks m.returnCount fuel frame

abbrev WireResult := Bool × Array UInt64 × List (Option UInt8) × Array MemEvent

def expectedSnapshot (layout : MemoryLayout) (memory : Memory) : List (Option UInt8) :=
  layout.regions.flatMap fun r => (List.range r.size).map fun i => memory[r.base + i.toUInt64]?

def decodeEvent (invocations : Array Invocation) (header addr value : UInt64) : Except String MemEvent := do
  let some invocation := invocations[(header >>> 9).toNat]? | throw "invalid VeIR trace invocation"
  let op := if ((header >>> 8) &&& 1) == 0 then MemOp.load else MemOp.store
  let width := (header &&& 255).toNat
  unless 0 < width && width ≤ 8 do throw "invalid VeIR trace width"
  return ⟨invocation.tag, op, addr, width, value⟩

def decodeByte (byte : UInt64) : Except String (Option UInt8) :=
  if byte == 256 then .ok none
  else if byte ≤ 255 then .ok (some byte.toUInt8)
  else .error "invalid VeIR snapshot byte"

/-- Decode the emitted all-i64 wire. The invocation index in each header
    resolves to its full-width caller-supplied tag. -/
def decodeWire (layout : MemoryLayout) (calls : List Invocation) (traceCapacity : Nat)
    (wire : List UInt64) : Except String WireResult := do
  let words := wire.toArray
  let snapshotStart := 1 + calls.length
  let countSlot := snapshotStart + layout.totalSize
  let traceStart := countSlot + 1
  unless words.size == traceStart + 3 * traceCapacity do throw "invalid VeIR wire length"
  let flag := words[0]!
  unless flag ≤ 1 do throw "invalid VeIR trap flag"
  let returns := words.extract 1 snapshotStart
  let snapshot ← (words.extract snapshotStart countSlot).toList.mapM decodeByte
  let count := words[countSlot]!.toNat
  unless count ≤ traceCapacity do throw "invalid VeIR trace length"
  let invocations := calls.toArray
  let trace ← (Array.range count).mapM fun n =>
    let i := traceStart + 3 * n
    decodeEvent invocations words[i]! words[i + 1]! words[i + 2]!
  return (flag != 0, returns, snapshot, trace)

end Silmaril.Machine.BNIL.VeIRCore
