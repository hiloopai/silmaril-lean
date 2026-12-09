module

public import Lean.Data.Json
public import Varint

@[expose] public section

open Lean Silmaril.Machine.BNIL

namespace BnilVarint

inductive Tier where
  | llil | mlilSSA | hlilSSA
  deriving BEq, Repr, Inhabited

def Tier.name : Tier → String
  | .llil => "llil"
  | .mlilSSA => "mlil_ssa"
  | .hlilSSA => "hlil_ssa"

def tiers : List Tier := [.llil, .mlilSSA, .hlilSSA]

def names : Array String := #["sqlite3PutVarint", "putVarint64", "sqlite3GetVarint", "sqlite3VarintLen"]

def arity (id : Nat) : Nat := if id == fixtureABI.length then 1 else 2

structure RegisterSlice where
  backing : String
  offset : Nat
  bytes : Nat
  deriving Inhabited

structure ImportEnv where
  tier : Tier
  registers : Std.HashMap String RegisterSlice
  targets : Std.HashMap UInt64 Nat

abbrev Interner (α : Type) := StateT (Array α) (Except String)

def intern {α : Type} [BEq α] (name : α) : Interner α Nat := fun slots =>
  match slots.findIdx? (· == name) with
  | some i => .ok (i, slots)
  | none => .ok (slots.size, slots.push name)

/-- The frame is the RSP register, including in SSA functions. An exported
    variable called "rsp" has a separate identity. -/
inductive Binding where
  | reg (name : String)
  | flag (name : String)
  | ssa (name : String)
  deriving BEq, ReflBEq, LawfulBEq

/-- A load reserves an anonymous slot. No name from the export can look it
    up, even if the name is first encountered after the load. -/
abbrev ImportM := Interner (Option Binding)

def slot (name : Binding) : ImportM Nat := intern (some name)

def freshLoad : ImportM Nat := fun slots => .ok (slots.size, slots.push none)

def field (j : Json) (name : String) : Except String Json := j.getObjVal? name

def items (j : Json) : Except String (List (String × Json)) := return (← j.getObj?).toList

def arr (j : Json) : Except String (Array Json) := j.getArr?

def atJ (j : Json) (i : Nat) : Except String Json := j.getArrVal? i

def str (j : Json) : Except String String := j.getStr?

def nat (j : Json) : Except String Nat := j.getNat?

def number (j : Json) : Except String UInt64 := return ((← j.getInt?) % (2^64 : Int)).toNat.toUInt64

def requireSome {α : Type} (value : Option α) (message : String) : Except String α :=
  match value with | some present => .ok present | none => .error message

def parseLabel (s : String) : Except String Nat :=
  requireSome s.toNat? s!"invalid block label \"{s}\""

def opSize (j : Json) : Except String (String × Nat) :=
  return (← str (← atJ j 0), ← nat (← atJ j 1))

def tierOpcode (tier : Tier) (j : Json) : Except String (String × Nat) := do
  let (op, size) ← opSize j
  let excluded := if tier == .llil then
    ["LOAD_SSA", "STORE_SSA", "VAR_SSA", "VAR_SSA_FIELD", "VAR_ALIASED",
     "SET_VAR_ALIASED", "SET_VAR_SSA", "VAR_PHI", "MEM_PHI", "CALL_SSA",
     "TAILCALL_SSA", "ADDRESS_OF"]
  else
    ["LOAD", "STORE", "REG", "SET_REG", "FLAG", "SET_FLAG", "CALL", "TAILCALL", "POP"]
  if excluded.contains op then
    throw s!"opcode {op} is not admitted in {tier.name}"
  return (op, size)

def parseReg (env : ImportEnv) (j : Json) : Except String RegisterSlice := do
  let reg ← str j
  requireSome (env.registers[reg]?) s!"unknown register slice {reg}"

def scalarWidth (size : Nat) : Nat := if size == 0 then 1 else size * 8

def decodeBinary : String → Option Binary
  | "ADD" => some .add | "SUB" => some .sub | "AND" => some .and | "OR" => some .or
  | "LSL" => some .shl | "LSR" => some .lshr
  | "CMP_E" => some .eq | "CMP_NE" => some .ne | "CMP_SGE" => some .sge
  | "CMP_ULE" => some .ule | "CMP_UGT" => some .ugt
  | _ => none

def stackAddr (offset : UInt64) : ImportM Expr :=
  return .binary .add (.var 64 (← slot (.reg "rsp"))) (.literal 64 offset)

def slice (id offset width : Nat) : Expr :=
  if offset == 0 then .var width id
  else .cast .trunc width (.binary .lshr (.var 64 id) (.literal 64 offset.toUInt64))

abbrev ExprM := StateT (Array Stmt) ImportM

/-- Recursive operand lookup carries the strict subtree proof. Like `atJ`,
    it reports malformed arrays and missing operands to the caller. -/
def child (j : Json) (i : Nat) : Except String { x : Json // sizeOf x < sizeOf j } :=
  match j with
  | .arr a =>
    match h : a[i]? with
    | some x => .ok ⟨x, by
        have := Array.sizeOf_lt_of_mem (Array.mem_of_getElem? h)
        simp
        omega⟩
    | none => .error s!"index out of bounds: {i}"
  | _ => .error "array expected"

def expression (env : ImportEnv) (j : Json) : ExprM Expr := do
  let (op, size) ← liftM (tierOpcode env.tier j)
  let bits := scalarWidth size
  let arg i := liftM (atJ j i)
  let operand i := do
    let sub ← liftM (child j i)
    expression env sub.val
  match op with
  | "CONST" | "CONST_PTR" => return .literal bits (← liftM (number (← arg 2)))
  | "REG" =>
    let reg ← liftM (parseReg env (← arg 2))
    unless reg.bytes == size do throw "register width mismatch"
    return slice (← liftM (slot (.reg reg.backing))) (reg.offset * 8) bits
  | "FLAG" =>
    let flag ← liftM (str (← arg 2))
    unless flag == "cond:0" do throw s!"unknown flag {flag}"
    return .var 1 (← liftM (slot (.flag flag)))
  | "VAR_SSA" | "VAR_SSA_FIELD" =>
    let name ← liftM (str (← arg 2))
    let offset ← if op == "VAR_SSA_FIELD" then liftM (nat (← arg 3)) else pure 0
    return slice (← liftM (slot (.ssa name))) (offset * 8) bits
  | "ADDRESS_OF" => liftM (stackAddr (← liftM (number (← arg 2))))
  | "LOAD" | "LOAD_SSA" | "VAR_ALIASED" =>
    let addr ← if op == "VAR_ALIASED" then liftM (stackAddr (← liftM (number (← arg 2))))
      else operand 2
    let statements ← get
    let dst ← liftM freshLoad
    set (statements.push (.load dst size .little addr))
    return .var bits dst
  | "ZX" | "SX" | "LOW_PART" =>
    return .cast (if op == "SX" then .sext else if op == "ZX" then .zext else .trunc)
      bits (← operand 2)
  | _ =>
    let some bin := decodeBinary op | throw s!"unsupported {env.tier.name} expression {op}"
    let lhs ← operand 2
    let rhs ← operand 3
    unless bin == .shl || bin == .lshr || lhs.width == rhs.width do
      throw s!"inconsistent operand widths in {op}: {lhs.width} and {rhs.width}"
    unless bin.comparison || lhs.width == bits do throw s!"inconsistent output width in {op}"
    return .binary bin lhs rhs
termination_by sizeOf j
decreasing_by exact sub.property

def lowerExpr (env : ImportEnv) (j : Json) : ImportM (Expr × Array Stmt) :=
  (expression env j).run #[]

def getArgs (env : ImportEnv) (j : Json) : ExprM (List Expr) := do
  let argv ← liftM (arr j)
  argv.toList.mapM (expression env)

def target (env : ImportEnv) (j : Json) : Except String Nat := do
  let (op, size) ← opSize j
  unless op == "CONST_PTR" && size == 8 do throw "expected direct tail-call address"
  let address ← number (← atJ j 2)
  requireSome (env.targets[address]?) s!"unknown direct target {address}"

def lowerStmt (env : ImportEnv) (j : Json) : ExprM Stmt := do
  let (op, size) ← liftM (tierOpcode env.tier j)
  let arg i := liftM (atJ j i)
  match op with
  | "SET_REG" =>
    let reg ← liftM (parseReg env (← arg 2))
    unless reg.offset == 0 && (reg.bytes == 4 || reg.bytes == 8) && reg.bytes == size do
      throw "unsupported x86 register write"
    let rhs ← expression env (← arg 3)
    return .assign (← liftM (slot (.reg reg.backing))) (.cast .zext 64 (.cast .trunc (8 * size) rhs))
  | "SET_FLAG" | "SET_VAR_SSA" =>
    let dst ← liftM (str (← arg 2))
    unless op != "SET_FLAG" || dst == "cond:0" do throw "unsupported flag write"
    let binding := if op == "SET_FLAG" then Binding.flag dst else .ssa dst
    return .assign (← liftM (slot binding)) (← expression env (← arg 3))
  | "STORE" | "STORE_SSA" | "SET_VAR_ALIASED" =>
    let addr ← if op == "SET_VAR_ALIASED" then liftM (stackAddr (← liftM (number (← arg 2))))
      else expression env (← arg 2)
    let value ← expression env (← arg (if op == "STORE" then 3 else 5))
    return .store size .little addr value
  | _ => throw s!"unsupported {env.tier.name} statement {op}"

def lowerTerm (env : ImportEnv) (j : Json) : ExprM Silmaril.Machine.BNIL.Term := do
  let (op, _) ← liftM (tierOpcode env.tier j)
  let arg i := liftM (atJ j i)
  match op with
  | "GOTO" => return .br (← liftM (nat (← arg 2)))
  | "IF" =>
    return .condBr (← expression env (← arg 2)) (← liftM (nat (← arg 3))) (← liftM (nat (← arg 4)))
  | "RET" =>
    if env.tier == .llil then
      let pop ← arg 2
      unless (← liftM (opSize pop)) == ("POP", 8) do throw "unsupported return linkage"
      return .ret (.var 32 (← liftM (slot (.reg "rax"))))
    let values ← getArgs env (← arg 2)
    let [value] := values | throw "expected single return value"
    return .ret value
  | "TAILCALL" | "TAILCALL_SSA" =>
    let id ← liftM (target env (← arg 2))
    let args ← if op == "TAILCALL_SSA" then getArgs env (← arg 3)
      else (["rdi", "rsi"].take (arity id)).mapM fun name => return .var 64 (← liftM (slot (.reg name)))
    unless args.length == arity id do throw "tail argument count mismatch"
    return .tailCall id (args ++ [.var 64 (← liftM (slot (.reg "rsp")))])
  | _ => throw s!"unsupported {env.tier.name} terminator {op}"

def isTerminator (op : String) : Bool := ["RET", "TAILCALL", "TAILCALL_SSA", "IF", "GOTO"].contains op

def successors (j : Json) : Except String (List Nat) := do
  match (← opSize j).1 with
  | "GOTO" => return [← nat (← atJ j 2)]
  | "IF" => return [← nat (← atJ j 3), ← nat (← atJ j 4)]
  | "TAILCALL" | "TAILCALL_SSA" | "RET" => return []
  | op => throw s!"invalid block terminator {op}"

structure SsaBlock where
  label : Nat
  phis : Json
  memPhi : Json
  body : Array Json
  deriving Inhabited

def readBlocks (j : Json) : Except String (Array SsaBlock) := do
  let blocks ← (← items j).toArray.mapM fun (label, block) => do
    let body ← arr (← field block "body")
    unless body.size > 0 do throw "empty SSA block"
    return ⟨← parseLabel label, ← field block "phis", ← field block "memory_phi", body⟩
  return blocks.qsort (·.label < ·.label)

def edges (j : Json) : Except String (List (Nat × Json)) := do
  (← items j).mapM fun (label, value) => return (← parseLabel label, value)

/-- Visit all exported operations, descending through operand lists as well
    as instruction nodes. JSON object fields are outside the operand grammar. -/
def checkNodes (node : Json) (check : String → Json → Except String Unit) :
    Except String Unit := do
  if let .arr values := node then
    if let .ok op := str (values[0]?.getD .null) then check op node
    for _h : value in values do
      checkNodes value check
termination_by sizeOf node
decreasing_by
  have := Array.sizeOf_lt_of_mem _h
  simp_all
  omega

def validateReads (node : Json) (current : Nat) : Except String Unit :=
  checkNodes node fun op j => do
    if ["LOAD_SSA", "VAR_ALIASED"].contains op then
      let version ← nat (← atJ j 3)
      unless version == current do
        throw s!"read uses memory version {version} but current version is {current}"

def checkMemBody (block : SsaBlock) (incoming : Nat) : Except String Nat := do
  let mut current := incoming
  for statement in block.body do
    validateReads statement current
    let (op, _) ← opSize statement
    if ["STORE_SSA", "SET_VAR_ALIASED", "TAILCALL_SSA"].contains op then
      let source ← nat (← atJ statement 4)
      unless source == current do throw s!"stale memory source in {op} at block {block.label}"
      unless op == "TAILCALL_SSA" do
        let next ← nat (← atJ statement 3)
        unless next != current do throw s!"memory assignment reuses version {current}"
        current := next
  return current

/-- A locally defined phi operand must be available on the selected incoming
    edge. Walk backwards from the predecessor, stopping at the definition.
    Reaching entry without it gives a counterexample to dominance. This
    cannot recover the exporter's choice between two available operands. -/
def checkPhiSources (blocks : Array SsaBlock) (preds : Std.HashMap Nat (List Nat)) :
    Except String Unit := do
  let mut defs : Std.HashMap String Nat := {}
  for b in blocks do
    for (name, _) in ← items b.phis do
      defs := defs.insert name b.label
    for j in b.body do
      if (← opSize j).1 == "SET_VAR_SSA" then
        defs := defs.insert (← str (← atJ j 2)) b.label
  for b in blocks do
    for (_, phi) in ← items b.phis do
      for (pred, input) in ← edges phi do
        let name ← str input
        -- Parameters and incoming undefined values have no local definition.
        let some origin := defs[name]? | continue
        let mut work := [pred]
        let mut seen := []
        -- Each visited block enqueues its incoming edges once. The CFG has
        -- at most two outgoing edges per block.
        for _ in [:2 * blocks.size + 1] do
          let label :: rest := work | break
          work := rest
          if label == origin || seen.contains label then continue
          if label == 0 then throw s!"phi input {name} unavailable on edge {pred} -> {b.label}"
          seen := label :: seen
          work := preds.getD label [] ++ work
        unless work.isEmpty do throw "incomplete phi availability check"

/-- Check every reachable CFG edge and selected memory version before erasing labels.
Stores and memory phis publish the one current byte image in this lift profile. -/
def validateSSA (blocks : Array SsaBlock) : Except String Unit := do
  let mut preds : Std.HashMap Nat (List Nat) := {}
  let mut pubVersions := [0]
  for block in blocks do
    for dst in ← successors block.body.back! do
      unless blocks.any (·.label == dst) do throw s!"missing successor {dst}"
      preds := preds.insert dst (block.label :: preds.getD dst [])
    if block.memPhi != .null then
      pubVersions := (← nat (← atJ block.memPhi 0)) :: pubVersions
    for instruction in block.body do
      let (op, _) ← opSize instruction
      if ["STORE_SSA", "SET_VAR_ALIASED"].contains op then
        pubVersions := (← nat (← atJ instruction 3)) :: pubVersions
      if op == "TAILCALL_SSA" then
        let output ← atJ instruction 5
        if output != .null then
          pubVersions := (← nat output) :: pubVersions
  unless pubVersions.eraseDups.length == pubVersions.length do throw "duplicate memory version definition"
  for block in blocks do
    let expected := (preds.getD block.label []).eraseDups
    let sameKeys (actual : List (Nat × Json)) : Bool :=
      actual.length == expected.length && expected.all (fun k => actual.any (·.1 == k))
    for (_, phi) in ← items block.phis do
      unless sameKeys (← edges phi) do throw s!"wrong phi predecessors at {block.label}"
    if block.memPhi != .null then
      unless sameKeys (← edges (← atJ block.memPhi 1)) do throw s!"wrong memory-phi predecessors at {block.label}"
  checkPhiSources blocks preds
  let mut work : List (Nat × Option Nat × Nat) := [(0, none, 0)]
  let mut seen : Std.HashMap Nat Nat := {}
  for _ in [:blocks.size * blocks.size + 1] do
    let (label, prev, version) :: pending := work | break
    work := pending
    let some block := blocks.find? (·.label == label) | throw s!"unknown SSA block {label}"
    let mut incoming := version
    if block.memPhi != .null then
      let some pred := prev | throw "memory phi at entry"
      let selected ← field (← atJ block.memPhi 1) (toString pred)
      unless (← nat selected) == version do throw s!"wrong incoming memory version at {label}"
      incoming ← nat (← atJ block.memPhi 0)
    if let some old := seen[label]? then
      unless old == incoming do throw s!"memory join without phi at {label}"
    else
      seen := seen.insert label incoming
      let outgoing ← checkMemBody block incoming
      work := work ++ (← successors block.body.back!).map (fun dst => (dst, some label, outgoing))
  unless work.isEmpty && seen.size == blocks.size do throw "incomplete SSA reachability"

def lowerBlock (env : ImportEnv) (label : Nat) (phis : List Phi) (instructions : Array Json)
    (fallthrough : Option Nat := none) : ImportM Block := do
  let last := instructions.back!
  let (op, _) ← liftM (opSize last)
  let terminated := isTerminator op
  let size := if terminated then instructions.size - 1 else instructions.size
  let mut body := #[]
  for j in instructions.extract 0 size do
    let (stmt, next) ← (lowerStmt env j).run body
    body := next.push stmt
  if terminated then
    let (term, statements) ← (lowerTerm env last).run body
    return ⟨label, phis, statements.toList, term⟩
  let some dst := fallthrough | throw "missing terminator"
  return ⟨label, phis, body.toList, .br dst⟩

def lowerSSA (env : ImportEnv) (il : Json) : ImportM (List Nat × Array Block) := do
  let blocks ← liftM (readBlocks (← liftM (field il "blocks")))
  liftM (validateSSA blocks)
  let params ← liftM (arr (← liftM (field il "params")))
  let params ← params.toList.mapM fun name => do slot (.ssa (← liftM (str name)))
  let frame ← slot (.reg "rsp")
  let blocks ← blocks.mapM fun b => do
    let phis ← (← liftM (items b.phis)).mapM fun (name, input) => do
      let dst ← slot (.ssa name)
      let sources ← (← liftM (edges input)).mapM fun (pred, json) => do
        let name ← liftM (str json)
        return (pred, ← slot (.ssa name))
      return ⟨dst, sources⟩
    lowerBlock env b.label phis b.body
  return (params ++ [frame], blocks)

def lowerLLIL (env : ImportEnv) (id : Nat) (instructions : Array Json) :
    ImportM (List Nat × Array Block) := do
  let params ← ((["rdi", "rsi"].take (arity id)) ++ ["rsp"]).mapM (slot ∘ Binding.reg)
  let mut starts := [0]
  for i in [:instructions.size] do
    let (op, _) ← liftM (opSize instructions[i]!)
    if isTerminator op then
      starts := starts ++ (← liftM (successors instructions[i]!))
      if i + 1 < instructions.size then starts := (i + 1) :: starts
  let leaders := starts.eraseDups.toArray.qsort (· < ·)
  let mut blocks := #[]
  for i in [:leaders.size] do
    let first := leaders[i]!
    unless first < instructions.size do throw "LLIL successor outside function"
    let next := leaders[i + 1]?
    let block ← lowerBlock env first [] (instructions.extract first (next.getD instructions.size)) next
    blocks := blocks.push block
  return (params, blocks)

def importTier (tier : Tier) (root : Json) : Except String Program := do
  let entries ← field root "functions"
  let mut registers : Std.HashMap String RegisterSlice := {}
  for (reg, value) in ← items (← field root "registers") do
    registers := registers.insert reg ⟨← str (← atJ value 0), ← nat (← atJ value 1),
      ← nat (← atJ value 2)⟩
  let mut targets : Std.HashMap UInt64 Nat := {}
  for (name, id) in names.toList.zipIdx do
    targets := targets.insert (← number (← field (← field entries name) "address")) id
  let env : ImportEnv := ⟨tier, registers, targets⟩
  let mut functions := #[]
  for (name, id) in names.toList.zipIdx do
    let entry ← field entries name
    let parse ← if tier == .llil then do
      pure (lowerLLIL env id (← arr (← field entry "instructions")))
    else do
      pure (lowerSSA env (← field entry tier.name))
    let ((params, blocks), slots) ← (parse.run #[]).mapError (s!"{tier.name}/{name}: " ++ ·)
    unless params.length == arity id + 1 do throw "wrong import parameter count"
    functions := functions.push ⟨params, slots.size, blocks⟩
  let program : Program := ⟨functions⟩
  program.validate.mapError (s!"{tier.name}: " ++ ·)
  return program

def importLLIL := importTier .llil
def importMLILSSA := importTier .mlilSSA
def importHLILSSA := importTier .hlilSSA

end BnilVarint
