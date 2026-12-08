module

public import Silmaril.Machine.BNIL.Defs

public section

namespace Silmaril.Machine.BNIL.VeIR

/-- The executable CLI's default interpreter handles LLVM memory and CFG
operations. This projection expands the acyclic call graph into one function.
Each expanded activation has its own scalar slots. All activations share only
the declared byte regions and the observation buffer. -/

def traceCapacity : Nat := 48

structure Output where
  nextName : Nat := 0
  nextSlot : Nat := 0
  blocks : Array (String × Array String) := #[]
  point : Nat := 0
  resumes : Array String := #[]
  constants : Std.HashMap (Nat × UInt64) String := {}
  constantDecls : Array String := #[]
  localValues : Std.HashMap Nat String := {}
  deriving Inhabited

abbrev Emit := StateT Output (Except String)

def fresh (tag : String) : Emit String := do
  let s ← get
  set {s with nextName := s.nextName + 1}
  return s!"{tag}{s.nextName}"

def begin (label : String) (args : List String := []) : Emit Unit := do
  let s ← get
  let text := if args.isEmpty then s!"^{label}:" else
    s!"^{label}(" ++ String.intercalate ", " args ++ "):"
  set {s with point := s.blocks.size, blocks := s.blocks.push (label, #[text]), localValues := {}}

def line (text : String) : Emit Unit := do
  let s ← get
  set {s with blocks := s.blocks.modify s.point (fun (label, rows) => (label, rows.push ("  " ++ text)))}

def inst (operation args inputs result : String) (attrs : String := "") : Emit String := do
  let dst ← fresh "v"
  let attributes :=  if attrs.isEmpty then "" else " <{" ++ attrs ++ "}>"
  line s!"%{dst} = \"llvm.{operation}\"({args}){attributes} : ({inputs}) -> {result}"
  return "%" ++ dst

def constant (n : UInt64) (width : Nat := 64) : Emit String := do
  if let some name := (← get).constants[(width, n)]? then return name
  let name := "%" ++ (← fresh "k")
  let decl := s!"  {name} = \"llvm.mlir.constant\"() " ++
    "<{value = " ++ s!"{n} : i{width}" ++ "}> : " ++ s!"() -> i{width}"
  modify fun s => {s with
    constants := s.constants.insert (width, n) name
    constantDecls := s.constantDecls.push decl}
  return name

def lit (n : Nat) : Emit String := constant n.toUInt64

def bin (op a b : String) (width : Nat := 64) : Emit String :=
  inst op s!"{a}, {b}" s!"i{width}, i{width}" s!"i{width}"

def cmp (pred : Nat) (a b : String) (width : Nat := 64) : Emit String :=
  inst "icmp" s!"{a}, {b}" s!"i{width}, i{width}" "i1" s!"predicate = {pred} : i64"

def convert (value : String) (src dst : Nat) (signed : Bool := false) : Emit String :=
  if src == dst then pure value
  else inst (if src > dst then "trunc" else if signed then "sext" else "zext")
    value s!"i{src}" s!"i{dst}"

def select (cond a b : String) (width : Nat := 64) : Emit String :=
  inst "select" s!"{cond}, {a}, {b}" s!"i1, i{width}, i{width}" s!"i{width}"

def gep (base elem : String) (idx : Nat) : Emit String :=
  inst "getelementptr" base "!llvm.ptr" "!llvm.ptr"
    s!"elem_type = {elem}, rawConstantIndices = array<i32: {idx}>"

def gepDyn (base elem index : String) : Emit String :=
  inst "getelementptr" s!"{base}, {index}" "!llvm.ptr, i64" "!llvm.ptr"
    s!"elem_type = {elem}, rawConstantIndices = array<i32: -2147483648>"

def load (ptr : String) (width : Nat := 64) : Emit String :=
  inst "load" ptr "!llvm.ptr" s!"i{width}" "alignment = 1 : i64"

def store (value ptr : String) (width : Nat := 64) : Emit Unit :=
  line (s!"\"llvm.store\"({value}, {ptr}) " ++
    "<{alignment = 1 : i64}> : " ++ s!"(i{width}, !llvm.ptr) -> ()")

def branch (target : String) (args : List (String × String) := []) : Emit Unit :=
  line (s!"\"llvm.br\"({String.intercalate ", " (args.map Prod.fst)}) [^{target}] : " ++
    s!"({String.intercalate ", " (args.map Prod.snd)}) -> ()")

def condBranch (cond yes no : String) : Emit Unit :=
  line (s!"\"llvm.cond_br\"({cond}) [^{yes}, ^{no}] " ++
    "<{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()")

def trapSlot : Nat := 0
def phaseSlot : Nat := 1
def putSlot : Nat := 2
def getSlot : Nat := 3
def lenSlot : Nat := 4
def writeCountSlot : Nat := 5
def writeMinSlot : Nat := 6
def writeMaxSlot : Nat := 7
def traceLenSlot : Nat := 8
def badWriteSlot : Nat := 9
def memoryResultSlot : Nat := 10
def firstLocalSlot : Nat := memoryResultSlot + 1

def requireInitialized (ptr : String) : Emit Unit := do
  let initialized ← cmp 0 (← load ptr 8) (← constant 1 8) 8
  let ready ← fresh "initialized"
  condBranch initialized ready "trap"
  begin ready

def readLocal (slot : Nat) : Emit String := do
  if let some value := (← get).localValues[slot]? then return value
  if slot >= firstLocalSlot then
    let cached := (← get).localValues
    requireInitialized s!"%slot_init{slot}"
    -- The success continuation has a single predecessor.
    modify fun s => {s with localValues := cached}
  let value ← load s!"%slot{slot}"
  modify fun s => {s with localValues := s.localValues.insert slot value}
  return value

def writeLocal (slot : Nat) (value : String) : Emit Unit := do
  store value s!"%slot{slot}"
  if slot >= firstLocalSlot then
    store (← constant 1 8) s!"%slot_init{slot}" 8
  modify fun s => {s with localValues := s.localValues.insert slot value}

def isNonzero (value : String) : Emit String := do cmp 1 value (← lit 0)

def opcode : Binary → String
  | .add => "add" | .sub => "sub" | .and => "and" | .or => "or" | .xor => "xor"
  | .shl => "shl" | .lshr => "lshr" | .ashr => "ashr"
  | _ => ""

def predicate : Binary → Nat
  | .eq => 0 | .ne => 1 | .slt => 2 | .sle => 3 | .sgt => 4 | .sge => 5
  | .ult => 6 | .ule => 7 | .ugt => 8 | .uge => 9
  | _ => 0

/-- Local slots store canonical i64 values. Expression operations use their
declared LLVM integer width, with conversion at each slot boundary. -/
def expression (base : Nat) : Expr → Emit String
  | .literal width value => constant (mask width value) width
  | .var width slot => do
    let value ← readLocal (base + slot)
    convert value 64 width
  | .unary .not arg => do
    let value ← expression base arg
    bin "xor" value (← constant (mask arg.width (~~~0)) arg.width) arg.width
  | .cast op width arg => do
    convert (← expression base arg) arg.width width (op == .sext)
  | .select cond yes no => do
    let c ← expression base cond
    let c ← if cond.width == 1 then pure c else cmp 1 c (← constant 0 cond.width) cond.width
    let onTrue ← fresh "select_true"
    let onFalse ← fresh "select_false"
    let join ← fresh "select_join"
    let result := "%" ++ (← fresh "selected")
    let kind := s!"i{yes.width}"
    condBranch c onTrue onFalse
    begin onTrue
    branch join [(← expression base yes, kind)]
    begin onFalse
    branch join [(← expression base no, kind)]
    begin join [s!"{result} : {kind}"]
    return result
  | .binary op lhs rhs => do
    let width := lhs.width
    let a ← expression base lhs
    let right ← expression base rhs
    if op == .shl || op == .lshr || op == .ashr then
      if rhs.width < 7 && (1 <<< rhs.width) <= width then
        return ← bin (opcode op) a (← convert right rhs.width width) width
      let count ← convert right rhs.width 64
      let inRange ← cmp 6 count (← lit width)
      let safe ← select inRange count (← lit 0)
      let b ← convert safe 64 width
      let shifted ← bin (opcode op) a b width
      let zero ← constant 0 width
      let overshift ← if op == .ashr then do
        let negative ← cmp 2 a zero width
        select negative (← constant (mask width (~~~0)) width) zero width
      else pure zero
      select inRange shifted overshift width
    else
      if op.comparison then cmp (predicate op) a right width else bin (opcode op) a right width

def word (base : Nat) (expr : Expr) : Emit String := do
  convert (← expression base expr) expr.width 64

def condition (base : Nat) (expr : Expr) : Emit String := do
  let value ← expression base expr
  if expr.width == 1 then pure value else cmp 1 value (← constant 0 expr.width) expr.width

def emitMemory (dst : Option Nat) (width : Nat) (endian : Endian)
    (address value : String) : Emit Unit := do
  let join ← fresh "resume"
  let s ← get
  set {s with resumes := s.resumes.push join}
  let width ← lit width
  let little ← lit (if endian == .little then 1 else 0)
  let op ← lit (if dst.isSome then 0 else 1)
  let resume ← lit s.resumes.size
  branch "access" ([(address, "i64"), (value, "i64"), (width, "i64"),
    (little, "i64"), (op, "i64"), (resume, "i64")])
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
    let initialized ← load s!"%slot_init{slot}" 8
    let value ← load s!"%slot{slot}"
    updates := (base + phi.dst, value, initialized) :: updates
  for (slot, value, initialized) in updates do
    store value s!"%slot{slot}"
    store initialized s!"%slot_init{slot}" 8
  branch (blockName site target)

structure Instance where
  entryBlock : String
  params : List Nat
  base : Nat
  locals : Nat
  deriving Inhabited

def enter (activation : Instance) (args : List String) : Emit Unit := do
  unless args.length == activation.params.length do throw "wrong argument count"
  let zero ← constant 0 8
  for slot in [activation.base : activation.base + activation.locals] do
    store zero s!"%slot_init{slot}" 8
  for (slot, value) in activation.params.zip args do
    writeLocal slot value
  branch activation.entryBlock

partial def lowerFunction (p : Program) (id result : Nat) (ret : String)
    (ancestors : List Nat) : Emit Instance := do
  if ancestors.contains id then throw "VeIR call expansion requires an acyclic graph"
  let some fn := p.functions[id]? | throw s!"unknown function {id}"
  let some first := fn.blocks[0]? | throw "empty function"
  let base := (← get).nextSlot
  modify fun s => {s with nextSlot := s.nextSlot + fn.locals}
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
        let callee ← lowerFunction p child (base + dst) afterCall (id :: ancestors)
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
      let callee ← lowerFunction p child result ret (id :: ancestors)
      modify fun s => {s with point := callSite.point, localValues := callSite.localValues}
      enter callee (← args.mapM (word base))
  return ⟨blockName site first.label, fn.params.map (base + ·), base, fn.locals⟩

def regionDispatch (region : MemRegion) (index initOffset : Nat) : Emit Unit := do
  let name := s!"region{index}"
  begin name
  let base ← constant region.base
  let off ← bin "sub" "%address" base
  let present ← cmp 9 "%address" base
  let capacity ← lit region.size
  let widthFits ← cmp 7 "%width" capacity
  let limit ← bin "sub" capacity "%width"
  let offsetFits ← cmp 7 off limit
  let ok ← bin "and" present (← bin "and" widthFits offsetFits 1) 1
  let next := if index == 2 then "badAccess" else s!"region{index + 1}"
  condBranch ok s!"{name}ok" next
  begin s!"{name}ok"
  let ptr ← gepDyn s!"%r{index}" "i8" off
  let initIndex ← if initOffset == 0 then pure off else bin "add" off (← lit initOffset)
  let initPtr ← gepDyn "%byte_init" "i8" initIndex
  let isBuffer ← constant (if index == 0 then 1 else 0) 1
  branch "accessStart" [(ptr, "!llvm.ptr"), (initPtr, "!llvm.ptr"), (isBuffer, "i1")]

def memoryLoop : Emit Unit := do
  begin "accessStart" ["%resolved : !llvm.ptr", "%resolvedInit : !llvm.ptr", "%isBuffer : i1"]
  let zero ← lit 0
  branch "byteLoop" [(zero, "i64"), (zero, "i64")]
  begin "byteLoop" ["%index : i64", "%accum : i64"]
  condBranch (← cmp 6 "%index" "%width") "byteStep" "event"
  begin "byteStep"
  let one ← lit 1
  let be ← bin "sub" (← bin "sub" "%width" one) "%index"
  let index ← select (← isNonzero "%little") "%index" be
  let amount ← bin "shl" index (← lit 3)
  let ptr ← gepDyn "%resolved" "i8" "%index"
  let initialized ← gepDyn "%resolvedInit" "i8" "%index"
  let next ← bin "add" "%index" one
  condBranch (← isNonzero "%op") "putByte" "getByte"
  begin "putByte"
  store (← convert (← bin "lshr" "%data" amount) 64 8) ptr 8
  store (← constant 1 8) initialized 8
  branch "byteLoop" [(next, "i64"), ("%accum", "i64")]
  begin "getByte"
  requireInitialized initialized
  let byte ← convert (← load ptr 8) 8 64
  let bits ← bin "shl" byte amount
  let accum ← bin "or" "%accum" bits
  branch "byteLoop" [(next, "i64"), (accum, "i64")]

def emitEvent (layout : MemoryLayout) : Emit Unit := do
  begin "event"
  let count ← readLocal traceLenSlot
  condBranch (← cmp 6 count (← lit traceCapacity)) "writeTrace" "trap"
  begin "writeTrace"
  let isWrite ← isNonzero "%op"
  let payload ← select isWrite "%data" "%accum"
  writeLocal memoryResultSlot payload
  let phase ← readLocal phaseSlot
  let header ← bin "or" (← bin "shl" phase (← lit 9))
    (← bin "or" (← bin "shl" "%op" (← lit 8)) "%width")
  let index ← bin "mul" count (← lit 3)
  for (value, i) in [header, "%address", payload].zipIdx do
    let index ← if i == 0 then pure index else bin "add" index (← lit i)
    store value (← gepDyn "%trace" "i64" index)
  writeLocal traceLenSlot (← bin "add" count (← lit 1))
  let track ← bin "and" "%isBuffer" (← bin "and" isWrite (← cmp 0 phase (← lit 0)) 1) 1
  condBranch track "bounds" "dispatch"
  begin "bounds"
  let oldCount ← readLocal writeCountSlot
  let min ← readLocal writeMinSlot
  let max ← readLocal writeMaxSlot
  let minAddr ← bin "sub" "%address" (← constant layout.buffer.base)
  let maxAddr ← bin "add" minAddr (← bin "sub" "%width" (← lit 1))
  let lower ← bin "or" (← cmp 0 oldCount (← lit 0)) (← cmp 6 minAddr min) 1
  writeLocal writeMinSlot (← select lower minAddr min)
  writeLocal writeMaxSlot (← select (← cmp 8 maxAddr max) maxAddr max)
  writeLocal writeCountSlot (← bin "add" oldCount "%width")
  branch "dispatch"

partial def dispatchTree (label : String) (resumes : Array String) (low high : Nat) : Emit Unit := do
  begin label
  if high <= low + 1 then
    branch (resumes[low]?.getD "trap")
  else
    let mid := (low + high) / 2
    let left ← fresh "dl"
    let right ← fresh "dr"
    condBranch (← cmp 6 "%resume" (← lit mid)) left right
    dispatchTree left resumes low mid
    dispatchTree right resumes mid high

def memoryRuntime (layout : MemoryLayout) : Emit Unit := do
  begin "access" ["%address : i64", "%data : i64", "%width : i64", "%little : i64",
    "%op : i64", "%resume : i64"]
  branch "region0"
  let mut initOffset := 0
  for (region, i) in layout.regions.zipIdx do
    regionDispatch region i initOffset
    initOffset := initOffset + region.size
  begin "badAccess"
  let isEncode ← cmp 0 (← readLocal phaseSlot) (← lit 0)
  let isWrite ← isNonzero "%op"
  writeLocal badWriteSlot (← select (← bin "and" isEncode isWrite 1) "%width" (← lit 0))
  branch "trap"
  memoryLoop
  emitEvent layout
  let resumes := (← get).resumes
  dispatchTree "dispatch" resumes 0 resumes.size

def resultWire (layout : MemoryLayout) : Emit (List String) := do
  let flags ← readLocal trapSlot
  let put ← readLocal putSlot
  let got ← readLocal getSlot
  let len ← readLocal lenSlot
  let decoded ← load "%r1"
  let stats ← [writeCountSlot, writeMinSlot, writeMaxSlot, badWriteSlot].mapM readLocal
  let bytes ← (List.range layout.buffer.size).mapM fun i => do
    let ptr ← gep "%r0" "i8" i
    convert (← load ptr 8) 8 64
  let n ← readLocal traceLenSlot
  let trace ← (List.range (traceCapacity * 3)).mapM fun i => do load (← gep "%trace" "i64" i)
  return [flags, put, got, decoded, len] ++ stats ++ bytes ++ [n] ++ trace

/-- Validate the bytes consumed by the varint observation on normal exit.
The trap path can still serialize the diagnostic wire. -/
def checkResult (layout : MemoryLayout) : Emit Unit := do
  begin "checkResult"
  let count ← readLocal putSlot
  condBranch (← cmp 7 count (← lit layout.buffer.size)) "resultBytes" "trap"
  begin "resultBytes"
  for i in [:8] do
    requireInitialized (← gep "%byte_init" "i8" (layout.buffer.size + i))
  branch "checkEncoded" [(← lit 0, "i64")]
  begin "checkEncoded" ["%checkedIndex : i64"]
  condBranch (← cmp 6 "%checkedIndex" count) "encodedByte" "finish"
  begin "encodedByte"
  requireInitialized (← gepDyn "%byte_init" "i8" "%checkedIndex")
  branch "checkEncoded" [(← bin "add" "%checkedIndex" (← lit 1), "i64")]

def runtime (p : Program) (layout : MemoryLayout) (abi : VarintABI) (word : UInt64)
    (direct : Bool) : Emit (List String) := do
  let mut i := 0
  for (phase, target, argv) in invocations abi layout word direct do
    let result := match phase with | .encode => putSlot | .decode => getSlot | .measure => lenSlot
    let after := if i == 2 then "checkResult" else s!"phase{i + 1}"
    let activation ← lowerFunction p target result after []
    begin s!"phase{i}"
    writeLocal phaseSlot (← constant phase.code)
    enter activation (← argv.mapM (constant ·))
    i := i + 1
  begin "trap"
  writeLocal trapSlot (← lit 1)
  branch "finish"
  checkResult layout
  memoryRuntime layout
  begin "finish"
  let results ← resultWire layout
  let types := String.intercalate ", " (results.map (fun _ => "i64"))
  line s!"\"func.return\"({String.intercalate ", " results}) : ({types}) -> ()"
  return results

def header (layout : MemoryLayout) (slots : Nat) : Emit Unit := do
  begin "entry"
  let arenaSize ← lit slots
  line ("%arena = \"llvm.alloca\"(" ++ arenaSize ++ ") <{elem_type = i64}> : (i64) -> !llvm.ptr")
  for slot in [:slots] do
    line (s!"%slot{slot} = \"llvm.getelementptr\"(%arena) " ++
      "<{elem_type = i64, rawConstantIndices = array<i32: " ++ toString slot ++ ">}> : (!llvm.ptr) -> !llvm.ptr")
  line ("%local_init = \"llvm.alloca\"(" ++ arenaSize ++ ") <{elem_type = i8}> : (i64) -> !llvm.ptr")
  for slot in [firstLocalSlot:slots] do
    line (s!"%slot_init{slot} = \"llvm.getelementptr\"(%local_init) " ++
      "<{elem_type = i8, rawConstantIndices = array<i32: " ++ toString slot ++ ">}> : (!llvm.ptr) -> !llvm.ptr")
  let traceSize ← lit (traceCapacity * 3)
  line ("%trace = \"llvm.alloca\"(" ++ traceSize ++ ") <{elem_type = i64}> : (i64) -> !llvm.ptr")
  let zero ← lit 0
  let byte ← constant 0 8
  let totalBytes ← lit (layout.regions.foldl (fun n region => n + region.size) 0)
  line ("%byte_init = \"llvm.alloca\"(" ++ totalBytes ++ ") <{elem_type = i8}> : (i64) -> !llvm.ptr")
  let mut initOffset := 0
  for (region, index) in layout.regions.zipIdx do
    let len ← lit region.size
    line (s!"%r{index} = \"llvm.alloca\"({len}) " ++ "<{elem_type = i8}> : (i64) -> !llvm.ptr")
    for off in [:region.size] do
      store byte (← gep s!"%r{index}" "i8" off) 8
      store byte (← gep "%byte_init" "i8" (initOffset + off)) 8
    initOffset := initOffset + region.size
  -- Give phi copies a defined backing word even when their flag is false.
  for slot in [:slots] do
    store zero s!"%slot{slot}"
  branch "clear" [(zero, "i64")]
  begin "clear" ["%clearIndex : i64"]
  condBranch (← cmp 6 "%clearIndex" traceSize) "clearStep" "phase0"
  begin "clearStep"
  store zero (← gepDyn "%trace" "i64" "%clearIndex")
  let index ← bin "add" "%clearIndex" (← lit 1)
  branch "clear" [(index, "i64")]

def emit (p : Program) (layout : MemoryLayout) (abi : VarintABI) (word : UInt64)
    (direct : Bool := false) : Except String String := do
  unless layout.valid && layout.result.size >= 8 do throw "invalid VeIR varint layout"
  let (result, body) ← (runtime p layout abi word direct).run {nextSlot := firstLocalSlot}
  let (_, setup) ← (header layout body.nextSlot).run {body with blocks := #[], localValues := {}}
  let types := String.intercalate ", " (result.map (fun _ => "i64"))
  let entry := setup.blocks[0]!.2
  let layoutBlocks := (setup.blocks.toList.drop 1 ++ body.blocks.toList).flatMap (·.2.toList)
  let blocks := [entry[0]!] ++ setup.constantDecls.toList ++ entry.toList.drop 1 ++ layoutBlocks
  let signature := "  \"func.func\"() <{sym_name = \"main\", function_type = () -> (" ++ types ++ ")}> ({\n"
  return "\"builtin.module\"() ({\n" ++ signature ++ String.intercalate "\n" blocks ++
    "\n  }) : () -> ()\n}) : () -> ()\n"

end Silmaril.Machine.BNIL.VeIR
