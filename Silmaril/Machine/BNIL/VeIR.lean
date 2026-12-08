module

public import Silmaril.Machine.BNIL.VeIRCore

@[expose] public section

namespace Silmaril.Machine.BNIL.VeIR

open VeIRCore

structure DraftBlock where
  label : String
  args : List Ref
  body : Array Instruction := #[]
  term : Option Terminator := none
  deriving Inhabited

structure Output where
  nextName : Nat := 0
  firstLocalSlot : Nat := 0
  nextSlot : Nat := 0
  blocks : Array DraftBlock := #[]
  point : Nat := 0
  resumes : Array String := #[]
  constants : Std.HashMap (Nat × UInt64) Ref := {}
  constantDecls : Array Instruction := #[]
  localValues : Std.HashMap Nat Ref := {}
  deriving Inhabited

abbrev Emit := StateT Output (Except String)

def fresh (tag : String) : Emit String := do
  let s ← get
  set {s with nextName := s.nextName + 1}
  return s!"{tag}{s.nextName}"

def intRef (name : String) (width : Width := w64) : Ref := ⟨name, .int width⟩

def ptrRef (name : String) : Ref := ⟨name, .ptr⟩

def begin (label : String) (args : List Ref := []) : Emit Unit := do
  let s ← get
  let block : DraftBlock := ⟨label, args, #[], none⟩
  set {s with point := s.blocks.size, blocks := s.blocks.push block, localValues := {}}

def addInstruction (instr : Instruction) : Emit Unit :=
  modify fun s => {s with blocks := s.blocks.modify s.point fun b => {b with body := b.body.push instr}}

def terminate (term : Terminator) : Emit Unit :=
  modify fun s => {s with blocks := s.blocks.modify s.point fun b => {b with term := some term}}

def bindNamed (name : String) (op : Op) : Emit Unit := addInstruction (.bind name op)

def inst (op : Op) : Emit Ref := do
  let name := "%" ++ (← fresh "v")
  bindNamed name op
  return ⟨name, op.resultType⟩

def constant (n : UInt64) (width : Nat := 64) : Emit Ref := do
  if let some ref := (← get).constants[(width, n)]? then return ref
  let w ← Width.checked width
  let name := "%" ++ (← fresh "k")
  let ref := intRef name w
  modify fun s => {s with
    constants := s.constants.insert (width, n) ref
    constantDecls := s.constantDecls.push (.bind name (.const w (mask width n)))}
  return ref

def lit (n : Nat) : Emit Ref := constant n.toUInt64

def bin (op : BinOp) (a b : Ref) (width : Nat := 64) : Emit Ref := do
  inst (.binop op (← Width.checked width) a b)

def cmp (pred : Pred) (a b : Ref) (width : Nat := 64) : Emit Ref := do
  inst (.icmp pred (← Width.checked width) a b)

def convert (value : Ref) (src dst : Nat) (signed : Bool := false) : Emit Ref := do
  if src == dst then return value
  let fromWidth ← Width.checked src
  let toWidth ← Width.checked dst
  inst (if src > dst then .trunc fromWidth toWidth value else
    if signed then .sext fromWidth toWidth value else .zext fromWidth toWidth value)

def select (cond a b : Ref) (width : Nat := 64) : Emit Ref := do
  inst (.select cond a b (← Width.checked width))

def gepOp (base : Ref) (elem : Element) (index : Nat) : Emit Op := do
  if index < 2^31 then return .gepConst elem base index
  return .gepDyn elem base (← lit index)

def gep (base : Ref) (elem : Element) (idx : Nat) : Emit Ref := do
  inst (← gepOp base elem idx)

def gepDyn (base : Ref) (elem : Element) (index : Ref) : Emit Ref :=
  inst (.gepDyn elem base index)

def load (ptr : Ref) (elem : Element := .i64) : Emit Ref := inst (.load elem ptr)

def store (value ptr : Ref) (elem : Element := .i64) : Emit Unit :=
  addInstruction (.store elem value ptr)

def branch (target : String) (args : List Ref := []) : Emit Unit := terminate (.br ⟨target, args⟩)

def condBranch (cond : Ref) (yes no : String) : Emit Unit :=
  terminate (.condBr cond ⟨yes, []⟩ ⟨no, []⟩)

def trapSlot : Nat := 0
def invocationSlot : Nat := 1
def traceCountSlot : Nat := 2
def memoryResultSlot : Nat := 3
def firstReturnSlot : Nat := memoryResultSlot + 1

def requireInitialized (ptr : Ref) : Emit Unit := do
  let initialized ← cmp .eq (← load ptr .i8) (← constant 1 8) 8
  let ready ← fresh "initialized"
  condBranch initialized ready "trap"
  begin ready

def readLocal (slot : Nat) : Emit Ref := do
  if let some value := (← get).localValues[slot]? then return value
  if slot >= (← get).firstLocalSlot then
    let cached := (← get).localValues
    requireInitialized (ptrRef s!"%slot_init{slot}")
    -- The success continuation has a single predecessor.
    modify fun s => {s with localValues := cached}
  let value ← load (ptrRef s!"%slot{slot}")
  modify fun s => {s with localValues := s.localValues.insert slot value}
  return value

def writeLocal (slot : Nat) (value : Ref) : Emit Unit := do
  store value (ptrRef s!"%slot{slot}")
  if slot >= (← get).firstLocalSlot then
    store (← constant 1 8) (ptrRef s!"%slot_init{slot}") .i8
  modify fun s => {s with localValues := s.localValues.insert slot value}

def isNonzero (value : Ref) : Emit Ref := do cmp .ne value (← lit 0)

def opcode : Binary → BinOp
  | .add => .add | .sub => .sub | .and => .and | .or => .or | .xor => .xor
  | .shl => .shl | .lshr => .lshr | .ashr => .ashr
  | _ => .add

def predicate : Binary → Pred
  | .eq => .eq | .ne => .ne | .slt => .slt | .sle => .sle | .sgt => .sgt | .sge => .sge
  | .ult => .ult | .ule => .ule | .ugt => .ugt | .uge => .uge
  | _ => .eq

/-- A count with this width cannot encode an overshift. -/
def shortShift (rhsWidth width : Nat) : Bool := rhsWidth < 7 && (1 <<< rhsWidth) ≤ width

def emitShift (op : BinOp) (width rhsWidth : Nat) (a right : Ref) : Emit Ref := do
  if shortShift rhsWidth width then
    return ← bin op a (← convert right rhsWidth width) width
  let count ← convert right rhsWidth 64
  let inRange ← cmp .ult count (← lit width)
  let safe ← select inRange count (← lit 0)
  let b ← convert safe 64 width
  let shifted ← bin op a b width
  let zero ← constant 0 width
  let overshift ← if op = .ashr then do
    let negative ← cmp .slt a zero width
    select negative (← constant (mask width (~~~0)) width) zero width
  else pure zero
  select inRange shifted overshift width

/-- Local slots store canonical i64 values. Expression operations use their
declared LLVM integer width, with conversion at each slot boundary. -/
def expression (base : Nat) : Expr → Emit Ref
  | .literal width value => constant (mask width value) width
  | .var width slot => do
    let value ← readLocal (base + slot)
    convert value 64 width
  | .unary .not arg => do
    let value ← expression base arg
    bin .xor value (← constant (mask arg.width (~~~0)) arg.width) arg.width
  | .cast op width arg => do
    convert (← expression base arg) arg.width width (op == .sext)
  | .select cond yes no => do
    let c ← expression base cond
    let c ← if cond.width == 1 then pure c else cmp .ne c (← constant 0 cond.width) cond.width
    let onTrue ← fresh "select_true"
    let onFalse ← fresh "select_false"
    let join ← fresh "select_join"
    let result := intRef ("%" ++ (← fresh "selected")) (← Width.checked yes.width)
    condBranch c onTrue onFalse
    begin onTrue
    branch join [← expression base yes]
    begin onFalse
    branch join [← expression base no]
    begin join [result]
    return result
  | .binary op lhs rhs => do
    let width := lhs.width
    let a ← expression base lhs
    let right ← expression base rhs
    if op == .shl || op == .lshr || op == .ashr then
      emitShift (opcode op) width rhs.width a right
    else
      if op.comparison then cmp (predicate op) a right width else bin (opcode op) a right width

def word (base : Nat) (expr : Expr) : Emit Ref := do
  convert (← expression base expr) expr.width 64

def condition (base : Nat) (expr : Expr) : Emit Ref := do
  let value ← expression base expr
  if expr.width == 1 then pure value else cmp .ne value (← constant 0 expr.width) expr.width

def emitMemory (dst : Option Nat) (width : Nat) (endian : Endian)
    (address value : Ref) : Emit Unit := do
  let join ← fresh "resume"
  let s ← get
  set {s with resumes := s.resumes.push join}
  let width ← lit width
  let little ← lit (if endian == .little then 1 else 0)
  let op ← lit (if dst.isSome then 0 else 1)
  let resume ← lit s.resumes.size
  branch "access" [address, value, width, little, op, resume]
  begin join
  if let some slot := dst then
    writeLocal slot (← readLocal memoryResultSlot)

def emitStore (base width : Nat) (endian : Endian) (addr value : Expr) : Emit Unit := do
  let address ← word base addr
  let data ← word base (.cast .trunc (width * 8) value)
  emitMemory none width endian address data

def blockName (site : String) (pc : Nat) : String := s!"{site}_b{pc}"

def edge (site : String) (fn : Function) (base prev target : Nat) : Emit Unit := do
  let some dst := fn.blocks.find? (·.label == target) | throw s!"unknown target {target}"
  let mut updates := []
  for phi in dst.phis do
    let some (_, src) := phi.incoming.find? (·.1 == prev) | throw "missing phi edge"
    let slot := base + src
    -- Read the flag and backing value together. Lean copies the optional
    -- source; only a subsequent expression read requires initialization.
    let initialized ← load (ptrRef s!"%slot_init{slot}") .i8
    let value ← load (ptrRef s!"%slot{slot}")
    updates := (base + phi.dst, value, initialized) :: updates
  for (slot, value, initialized) in updates do
    store value (ptrRef s!"%slot{slot}")
    store initialized (ptrRef s!"%slot_init{slot}") .i8
  branch (blockName site target)

structure Instance where
  entryBlock : String
  params : List Nat
  base : Nat
  locals : Nat
  deriving Inhabited

def enter (activation : Instance) (args : List Ref) : Emit Unit := do
  unless args.length == activation.params.length do throw "wrong argument count"
  let zero ← constant 0 8
  for slot in [activation.base : activation.base + activation.locals] do
    store zero (ptrRef s!"%slot_init{slot}") .i8
  for (slot, value) in activation.params.zip args do
    writeLocal slot value
  branch activation.entryBlock

def reserveLocals (size : Nat) : Emit Nat := do
  let s ← get
  set {s with nextSlot := s.nextSlot + size}
  return s.nextSlot

def lowerActivation (p : Program) (id result : Nat) (ret : String)
    (ancestors : List Nat) : Nat → Emit Instance
  | 0 => throw "VeIR call expansion requires an acyclic graph"
  | fuel + 1 => do
    if ancestors.contains id then throw "VeIR call expansion requires an acyclic graph"
    let some fn := p.functions[id]? | throw s!"unknown function {id}"
    let some first := fn.blocks[0]? | throw "empty function"
    let base ← reserveLocals fn.locals
    let site ← fresh "fn"
    for b in fn.blocks do
      begin (blockName site b.label)
      for stmt in b.body do
        match stmt with
        | .assign dst value => writeLocal (base + dst) (← word base value)
        | .load dst width endian addr =>
          emitMemory (some (base + dst)) width endian (← word base addr) (← lit 0)
        | .store width endian addr value => emitStore base width endian addr value
        | .call dst child args =>
          let callSite ← get
          let afterCall ← fresh "afterCall"
          let callee ← lowerActivation p child (base + dst) afterCall (id :: ancestors) fuel
          modify fun s => {s with point := callSite.point, localValues := callSite.localValues}
          enter callee (← args.mapM (word base))
          begin afterCall
      match b.term with
      | .br dst => edge site fn base b.label dst
      | .condBr test yes no =>
        let yesEdge ← fresh "onTrue"
        let noEdge ← fresh "onFalse"
        condBranch (← condition base test) yesEdge noEdge
        begin yesEdge
        edge site fn base b.label yes
        begin noEdge
        edge site fn base b.label no
      | .ret value =>
        writeLocal result (← word base value)
        branch ret
      | .trap => branch "trap"
      | .tailCall child args =>
        let callSite ← get
        let callee ← lowerActivation p child result ret (id :: ancestors) fuel
        modify fun s => {s with point := callSite.point, localValues := callSite.localValues}
        enter callee (← args.mapM (word base))
    return ⟨blockName site first.label, fn.params.map (base + ·), base, fn.locals⟩

/-- Expand the acyclic call graph into one CFG. Distinct static call sites
    reserve disjoint slices of the shared slot allocation. -/
def lowerFunction (p : Program) (id result : Nat) (ret : String) : Emit Instance :=
  lowerActivation p id result ret [] p.functions.size

def regionDispatch (region : MemRegion) (index initOffset : Nat) (next : String) : Emit Unit := do
  let name := s!"region{index}"
  begin name
  let base ← constant region.base
  let off ← bin .sub (intRef "%address") base
  let present ← cmp .uge (intRef "%address") base
  let capacity ← lit region.size
  let widthFits ← cmp .ule (intRef "%width") capacity
  let limit ← bin .sub capacity (intRef "%width")
  let offsetFits ← cmp .ule off limit
  let ok ← bin .and present (← bin .and widthFits offsetFits 1) 1
  condBranch ok s!"{name}ok" next
  begin s!"{name}ok"
  let ptr ← gepDyn (ptrRef s!"%r{index}") .i8 off
  let initIndex ← if initOffset == 0 then pure off else bin .add off (← lit initOffset)
  let initPtr ← gepDyn (ptrRef "%byte_init") .i8 initIndex
  branch "accessStart" [ptr, initPtr]

def memoryLoop : Emit Unit := do
  begin "accessStart" [ptrRef "%resolved", ptrRef "%resolvedInit"]
  let zero ← lit 0
  branch "byteLoop" [zero, zero]
  begin "byteLoop" [intRef "%index", intRef "%accum"]
  condBranch (← cmp .ult (intRef "%index") (intRef "%width")) "byteStep" "event"
  begin "byteStep"
  let one ← lit 1
  let be ← bin .sub (← bin .sub (intRef "%width") one) (intRef "%index")
  let index ← select (← isNonzero (intRef "%little")) (intRef "%index") be
  let amount ← bin .shl index (← lit 3)
  let ptr ← gepDyn (ptrRef "%resolved") .i8 (intRef "%index")
  let initialized ← gepDyn (ptrRef "%resolvedInit") .i8 (intRef "%index")
  let next ← bin .add (intRef "%index") one
  condBranch (← isNonzero (intRef "%op")) "putByte" "getByte"
  begin "putByte"
  store (← convert (← bin .lshr (intRef "%data") amount) 64 8) ptr .i8
  store (← constant 1 8) initialized .i8
  branch "byteLoop" [next, intRef "%accum"]
  begin "getByte"
  requireInitialized initialized
  let byte ← convert (← load ptr .i8) 8 64
  let bits ← bin .shl byte amount
  let accum ← bin .or (intRef "%accum") bits
  branch "byteLoop" [next, accum]

def emitEvent (traceCapacity : Nat) : Emit Unit := do
  begin "event"
  let count ← readLocal traceCountSlot
  condBranch (← cmp .ult count (← lit traceCapacity)) "writeTrace" "trap"
  begin "writeTrace"
  let isWrite ← isNonzero (intRef "%op")
  let payload ← select isWrite (intRef "%data") (intRef "%accum")
  writeLocal memoryResultSlot payload
  let invocation ← readLocal invocationSlot
  let header ← bin .or (← bin .shl invocation (← lit 9))
    (← bin .or (← bin .shl (intRef "%op") (← lit 8)) (intRef "%width"))
  let index ← bin .mul count (← lit 3)
  for (value, i) in [header, intRef "%address", payload].zipIdx do
    let index ← if i == 0 then pure index else bin .add index (← lit i)
    store value (← gepDyn (ptrRef "%trace") .i64 index)
  writeLocal traceCountSlot (← bin .add count (← lit 1))
  branch "dispatch"

/-- The continuation network before assigning labels and emitting its
    comparisons. A split compares an unsigned i64 resume index with `pivot`. -/
inductive Dispatch where
  | leaf (target : String)
  | split (pivot : Nat) (left right : Dispatch)
  deriving Repr, Inhabited

def Dispatch.build (resumes : Array String) (low high : Nat) : Dispatch :=
  if high <= low + 1 then
    .leaf (resumes[low]?.getD "trap")
  else
    let mid := (low + high) / 2
    .split mid (build resumes low mid) (build resumes mid high)
termination_by high - low
decreasing_by all_goals omega

def Dispatch.route (resume : UInt64) : Dispatch → String
  | .leaf target => target
  | .split pivot left right =>
    if evalPred .ult w64 resume pivot.toUInt64 then left.route resume else right.route resume

/-- Child labels and node-local SSA names are derived from the path below
    the dispatch root. The rest of the builder never allocates these names. -/
def Dispatch.leftLabel (label : String) : String := label ++ "_l"
def Dispatch.rightLabel (label : String) : String := label ++ "_r"
def Dispatch.pivotRef (label : String) : Ref := intRef ("%dp_" ++ label)
def Dispatch.testRef (label : String) : Ref := intRef ("%dt_" ++ label) w1

def Dispatch.entryBlock (label : String) : Dispatch → VeIRCore.Block
  | .leaf target => ⟨label, [], #[], .br ⟨target, []⟩⟩
  | .split pivot _ _ =>
    let bound := pivotRef label
    let test := testRef label
    ⟨label, [], #[.bind bound.name (.const w64 pivot.toUInt64),
      .bind test.name (.icmp .ult w64 (intRef "%resume") bound)],
      .condBr test ⟨leftLabel label, []⟩ ⟨rightLabel label, []⟩⟩

def Dispatch.blocks (label : String) (tree : Dispatch) : List VeIRCore.Block :=
  tree.entryBlock label :: match tree with
    | .leaf _ => []
    | .split _ left right => left.blocks (leftLabel label) ++ right.blocks (rightLabel label)

def Dispatch.draftBlocks (label : String) (tree : Dispatch) : Array DraftBlock :=
  (tree.blocks label).toArray.map fun block => ⟨block.label, block.args, block.body, some block.term⟩

def emitDispatch (label : String) (tree : Dispatch) : Emit Unit :=
  modify fun s =>
    let blocks := s.blocks ++ tree.draftBlocks label
    {s with blocks, point := blocks.size - 1, localValues := {}}

def dispatchTree (label : String) (resumes : Array String) (low high : Nat) : Emit Unit :=
  emitDispatch label (Dispatch.build resumes low high)

def memoryRuntime (layout : MemoryLayout) (traceCapacity : Nat) : Emit Unit := do
  begin "access" [intRef "%address", intRef "%data", intRef "%width", intRef "%little",
    intRef "%op", intRef "%resume"]
  if layout.regions.isEmpty then
    branch "trap"
  else
    branch "region0"
    let mut initOffset := 0
    for (region, i) in layout.regions.zipIdx do
      let next := if i + 1 < layout.regions.length then s!"region{i + 1}" else "trap"
      regionDispatch region i initOffset next
      initOffset := initOffset + region.size
    memoryLoop
    emitEvent traceCapacity
    let resumes := (← get).resumes
    dispatchTree "dispatch" resumes 0 resumes.size

def resultWire (layout : MemoryLayout) (callCount traceCapacity : Nat) : Emit (List Ref) := do
  let trap ← readLocal trapSlot
  let returns ← (List.range callCount).mapM fun i => readLocal (firstReturnSlot + i)
  let mut bytes := #[]
  for (region, index) in layout.regions.zipIdx do
    for i in [:region.size] do
      let value ← load (← gep (ptrRef s!"%r{index}") .i8 i) .i8
      let initialized ← load (← gep (ptrRef "%byte_init") .i8 bytes.size) .i8
      let present ← cmp .eq initialized (← constant 1 8) 8
      bytes := bytes.push (← select present (← convert value 8 64) (← lit 256))
  let traceLen ← readLocal traceCountSlot
  let trace ← (List.range (traceCapacity * 3)).mapM fun i => do load (← gep (ptrRef "%trace") .i64 i)
  return [trap] ++ returns ++ bytes.toList ++ [traceLen] ++ trace

def runtime (p : Program) (layout : MemoryLayout) (calls : List Invocation)
    (traceCapacity : Nat) : Emit (List Ref) := do
  for (invocation, i) in calls.zipIdx do
    let after := if i + 1 < calls.length then s!"invoke{i + 1}" else "finish"
    let activation ← lowerFunction p invocation.target (firstReturnSlot + i) after
    begin s!"invoke{i}"
    writeLocal invocationSlot (← lit i)
    enter activation (← invocation.args.mapM (constant ·))
  begin "trap"
  writeLocal trapSlot (← lit 1)
  branch "finish"
  unless (← get).resumes.isEmpty do memoryRuntime layout traceCapacity
  begin "finish"
  let results ← resultWire layout calls.length traceCapacity
  terminate (.ret results)
  return results

def header (layout : MemoryLayout) (slots traceCapacity : Nat) (start : String) : Emit Unit := do
  begin "entry"
  let arenaSize ← lit slots
  bindNamed "%arena" (.alloca .arena .i64 arenaSize)
  for slot in [:slots] do
    bindNamed s!"%slot{slot}" (← gepOp (ptrRef "%arena") .i64 slot)
  bindNamed "%local_init" (.alloca .localInit .i8 arenaSize)
  for slot in [(← get).firstLocalSlot:slots] do
    bindNamed s!"%slot_init{slot}" (← gepOp (ptrRef "%local_init") .i8 slot)
  let traceSize ← lit (traceCapacity * 3)
  bindNamed "%trace" (.alloca .trace .i64 (← lit (max 1 (traceCapacity * 3))))
  let zero ← lit 0
  let byte ← constant 0 8
  let totalBytes ← lit (max 1 layout.totalSize)
  bindNamed "%byte_init" (.alloca .byteInit .i8 totalBytes)
  let mut initOffset := 0
  for (region, index) in layout.regions.zipIdx do
    let len ← lit region.size
    bindNamed s!"%r{index}" (.alloca (.region index) .i8 len)
    for off in [:region.size] do
      store byte (← gep (ptrRef s!"%r{index}") .i8 off) .i8
      store byte (← gep (ptrRef "%byte_init") .i8 (initOffset + off)) .i8
    initOffset := initOffset + region.size
  -- Give phi copies a defined backing word even when their flag is false.
  for slot in [:slots] do
    store zero (ptrRef s!"%slot{slot}")
  branch "clear" [zero]
  begin "clear" [intRef "%clearIndex"]
  condBranch (← cmp .ult (intRef "%clearIndex") traceSize) "clearStep" start
  begin "clearStep"
  store zero (← gepDyn (ptrRef "%trace") .i64 (intRef "%clearIndex"))
  let index ← bin .add (intRef "%clearIndex") (← lit 1)
  branch "clear" [index]

/-- Assemble the CFG and check its global label and SSA namespaces. -/
def finishModule (setup body : Output) (returnCount : Nat) : Except String VeIRModule := do
  let blocks ← (setup.blocks ++ body.blocks).mapIdxM fun i block => do
    let some term := block.term | throw s!"missing terminator for {block.label}"
    let instrs := if i == 0 then setup.constantDecls ++ block.body else block.body
    return (⟨block.label, block.args, instrs, term⟩ : VeIRCore.Block)
  let _ ← buildBlockMap blocks
  let _ ← checkDefinitions blocks
  return ⟨blocks, returnCount⟩

/-- Lower one trial to the CFG shared by the MLIR printer and the interpreter.
    The profile uses nonnegative i64 GEP byte offsets and records invocation
    indices in 55 bits. An i64 allocation element contributes eight bytes. -/
def lower (p : Program) (layout : MemoryLayout) (calls : List Invocation)
    (traceCapacity : Nat) : Except String VeIRModule := do
  unless layout.valid do throw "invalid VeIR memory layout"
  unless layout.totalSize < 2^63 && traceCapacity * 3 < 2^60 && calls.length < 2^55 do
    throw "VeIR layout, trace or invocation count exceeds the encoding limits"
  p.validate
  let firstLocalSlot := firstReturnSlot + calls.length
  let (result, body) ← (runtime p layout calls traceCapacity).run
    {firstLocalSlot, nextSlot := firstLocalSlot}
  unless body.nextSlot < 2^60 && body.resumes.size < 2^64 do
    throw "VeIR slot or continuation count exceeds the encoding limits"
  let start := if calls.isEmpty then "finish" else "invoke0"
  let (_, setup) ← (header layout body.nextSlot traceCapacity start).run
    {body with blocks := #[], localValues := {}}
  finishModule setup body result.length

def printType : Ty → String
  | .int w => s!"i{w.bits}"
  | .ptr => "!llvm.ptr"

def printBinOp : BinOp → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .and => "and" | .or => "or"
  | .xor => "xor" | .shl => "shl" | .lshr => "lshr" | .ashr => "ashr"

def names (args : List Ref) : String := String.intercalate ", " (args.map (·.name))

def types (args : List Ref) : String := String.intercalate ", " (args.map (printType ∘ Ref.ty))

def attributes (fields : String) : String := " <{" ++ fields ++ "}>"

def printOp (op : Op) : String :=
  let render (name : String) (args : List Ref) (attrs : String := "") :=
    s!"\"llvm.{name}\"({names args}){attrs} : ({types args}) -> {printType op.resultType}"
  let element (elem : Element) := "elem_type = " ++ printType elem.ty
  match op with
  | .const w n => render "mlir.constant" [] (attributes s!"value = {mask w.bits n} : i{w.bits}")
  | .binop code _ lhs rhs => render (printBinOp code) [lhs, rhs]
  | .icmp pred _ lhs rhs => render "icmp" [lhs, rhs] (attributes s!"predicate = {pred.code} : i64")
  | .trunc _ _ arg => render "trunc" [arg]
  | .zext _ _ arg => render "zext" [arg]
  | .sext _ _ arg => render "sext" [arg]
  | .select c a b _ => render "select" [c, a, b]
  | .alloca _ elem count => render "alloca" [count] (attributes (element elem))
  | .gepConst elem base idx => render "getelementptr" [base]
      (attributes (element elem ++ s!", rawConstantIndices = array<i32: {idx}>"))
  | .gepDyn elem base idx => render "getelementptr" [base, idx]
      (attributes (element elem ++ ", rawConstantIndices = array<i32: -2147483648>"))
  | .load _ ptr => render "load" [ptr] (attributes "alignment = 1 : i64")

def printInstruction : Instruction → String
  | .bind dst op => s!"{dst} = {printOp op}"
  | .store _ value ptr =>
    let args := [value, ptr]
    s!"\"llvm.store\"({names args}){attributes "alignment = 1 : i64"} : ({types args}) -> ()"

def printTerminator : Terminator → String
  | .br edge => s!"\"llvm.br\"({names edge.args}) [^{edge.target}] : ({types edge.args}) -> ()"
  | .condBr cond yes no =>
    let args := cond :: (yes.args ++ no.args)
    let segments := attributes s!"operandSegmentSizes = array<i32: 1, {yes.args.length}, {no.args.length}>"
    s!"\"llvm.cond_br\"({names args}) [^{yes.target}, ^{no.target}]{segments} : ({types args}) -> ()"
  | .ret values => s!"\"func.return\"({names values}) : ({types values}) -> ()"

def printBlock (b : VeIRCore.Block) : String :=
  let args := b.args.map fun a => s!"{a.name} : {printType a.ty}"
  let head := if args.isEmpty then s!"^{b.label}:" else
    s!"^{b.label}({String.intercalate ", " args}):"
  let body := b.body.toList.map printInstruction ++ [printTerminator b.term]
  head ++ "\n  " ++ String.intercalate "\n  " body

/-- Serialize each typed instruction and terminator as a generic MLIR operation. -/
def print (m : VeIRModule) : String :=
  let types := String.intercalate ", " (List.replicate m.returnCount "i64")
  let signature := "  \"func.func\"() <{sym_name = \"main\", function_type = () -> (" ++ types ++ ")}> ({\n"
  "\"builtin.module\"() ({\n" ++ signature ++
    String.intercalate "\n" (m.blocks.toList.map printBlock) ++ "\n  }) : () -> ()\n}) : () -> ()\n"

/-- Emit one trial for the default VeIR interpreter. See `VeIRCore.decodeWire`
    for the return format. Calls within a trial are expanded at their call sites. -/
def emit (p : Program) (layout : MemoryLayout) (calls : List Invocation)
    (traceCapacity : Nat := 48) : Except String String :=
  (lower p layout calls traceCapacity).map print

end Silmaril.Machine.BNIL.VeIR
