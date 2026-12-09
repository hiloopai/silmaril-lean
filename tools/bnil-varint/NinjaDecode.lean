module

public import Import
public import Silmaril.Machine.BNIL.Ninja.Defs

public section

open Lean Silmaril.Machine.BNIL Silmaril.Machine.BNIL.Ninja

namespace BnilVarint
namespace Decode

-- Keep the source name table independent of the importer's typed bindings.
private abbrev DecodeM := Interner String

/-- The export does not include implicit extension metadata. Accept only known
    x86-64 low slices. In particular an arbitrary four-byte slice cannot confer
    zero-extension semantics on an unknown backing register. -/
private def x86Slice : String → Option (String × Nat)
  | "al" => some ("rax", 1) | "cl" => some ("rcx", 1)
  | "dl" => some ("rdx", 1) | "sil" => some ("rsi", 1)
  | "eax" => some ("rax", 4) | "ecx" => some ("rcx", 4)
  | "edx" => some ("rdx", 4) | "esi" => some ("rsi", 4)
  | "r8d" => some ("r8", 4) | "r9d" => some ("r9", 4)
  | name => if ["rax", "rcx", "rdx", "rdi", "rsi", "rsp", "r8"].contains name then
      some (name, 8) else none

private def environment (tier : Tier) (root entries : Json) : Except String ImportEnv := do
  let mut registers : Std.HashMap String RegisterSlice := {}
  for (name, value) in ← items (← field root "registers") do
    let some (backing, bytes) := x86Slice name | throw s!"unsupported register {name}"
    let #[base, off, width] ← arr value | throw "expected register triple"
    unless (← str base) == backing && (← nat off) == 0 && (← nat width) == bytes do
      throw s!"invalid x86-64 slice for {name}"
    registers := registers.insert name ⟨backing, 0, bytes⟩
  let mut targets : Std.HashMap UInt64 Nat := {}
  for (name, id) in names.toList.zipIdx do
    let addr ← nat (← field (← field entries name) "address")
    unless addr < 2^64 && !targets.contains addr.toUInt64 do throw "invalid or duplicate target"
    targets := targets.insert addr.toUInt64 id
  return ⟨tier, registers, targets⟩

/-- Canonical numeric identifiers keep source variables disjoint from the
    implicit frame pointer, flag, and fresh load destinations. -/
private def ssaName (name : String) : Except String String := do
  let [base, version] := name.splitOn "#" | throw "expected SSA identifier#version"
  unless base.toNat?.map toString == some base && version.toNat?.map toString == some version do
    throw "noncanonical SSA name"
  return name

private def ssaSlot (name : String) : DecodeM Nat := do intern (← liftM (ssaName name))

private def unpack (env : ImportEnv) (j : Json) : DecodeM (String × Nat × List Json) := do
  let (op, size) ← liftM (tierOpcode env.tier j)
  unless [0, 1, 4, 8].contains size do throw s!"unsupported size {size} for {op}"
  return (op, size, (← liftM (arr j)).toList.drop 2)

private def stack (j : Json) : DecodeM Scalar := do
  let offset ← liftM j.getInt?
  unless -(2^63 : Int) ≤ offset && offset < 2^63 do throw "invalid stack offset"
  return .binary .add (.read 64 (← intern "rsp")) (.literal 64 (← liftM (number j)))

/-- Keep the opcode interpretation independent of the importer's table so
    that a changed lowering must still pass the structural certificate. -/
private def binary : String → Option Binary
  | "ADD" => some .add | "SUB" => some .sub | "AND" => some .and | "OR" => some .or
  | "LSL" => some .shl | "LSR" => some .lshr
  | "CMP_E" => some .eq | "CMP_NE" => some .ne | "CMP_SGE" => some .sge
  | "CMP_ULE" => some .ule | "CMP_UGT" => some .ugt
  | _ => none

/-- The recursion bound rejects deeper syntax, independently of execution
    budgets. Loads stay embedded, with a fresh name reserved for each one. -/
private def operand (env : ImportEnv) : Nat → Json → DecodeM Scalar
  | 0, _ => throw "operand nesting limit exceeded"
  | depth + 1, j => do
    let (op, size, args) ← unpack env j
    let bits := scalarWidth size
    let sub := operand env depth
    match op, args with
    | "CONST", [word] =>
      let n ← liftM word.getInt?
      unless size != 0 && -(2^(bits-1) : Int) ≤ n && n < 2^bits do throw "invalid constant"
      return .literal bits (← liftM (number word))
    | "REG", [name] =>
      let reg ← liftM (parseReg env name)
      unless reg.bytes == size do throw "register read size mismatch"
      return .read bits (← intern reg.backing)
    | "FLAG", [.str "cond:0"] =>
      unless size == 0 do throw "invalid flag read size"
      return .read 1 (← intern "cond:0")
    | "VAR_SSA", [.str name] => return .read bits (← ssaSlot name)
    | "VAR_SSA_FIELD", [.str name, offset] =>
      unless size == 1 && (← liftM (nat offset)) == 0 do throw "unsupported SSA field slice"
      return .read bits (← ssaSlot name)
    | "ADDRESS_OF", [off] =>
      unless size == (if env.tier == .mlilSSA then 0 else 8) do throw "invalid address size"
      stack off
    | "LOAD", [a] | "LOAD_SSA", [a, _] | "VAR_ALIASED", [a, _] =>
      let address ← if op == "VAR_ALIASED" then stack a else sub a
      unless size != 0 && address.width == 64 do throw "invalid load width"
      let dst ← intern s!"$load{(← get).size}"
      return .fetch dst size address
    | "ZX", [a] | "SX", [a] | "LOW_PART", [a] =>
      let value ← sub a
      unless size != 0 && (if op == "LOW_PART" then bits < value.width else value.width < bits) do
        throw s!"invalid size for {op}"
      return .cast (if op == "SX" then .sext else if op == "ZX" then .zext else .trunc) bits value
    | _, [a, b] =>
      let some bin := binary op | throw s!"unknown binary opcode {op}"
      let lhs ← sub a
      let rhs ← sub b
      if bin == .shl || bin == .lshr then
        let .literal 8 count := rhs | throw "expected immediate byte shift count"
        unless count.toNat < lhs.width do throw "shift count out of range"
      else
        unless lhs.width == rhs.width do throw s!"operand width mismatch in {op}"
      -- HLIL uses size zero for some comparisons. Their inputs still
      -- determine the comparison width and their result is always one bit.
      unless (size != 0 && lhs.width == bits) ||
          (bin.comparison && env.tier == .hlilSSA && size == 0) do
        throw s!"inconsistent size for {op}"
      return .binary bin lhs rhs
    | _, _ => throw s!"unsupported expression or wrong operand count for {op}"

private def scalar (env : ImportEnv) := operand env 64

private def instruction (env : ImportEnv) (j : Json) : DecodeM Instruction := do
  let (op, size, args) ← unpack env j
  match op, args with
  | "SET_REG", [name, rhs] =>
    let reg ← liftM (parseReg env name)
    let value ← scalar env rhs
    unless reg.backing != "rsp" && (size == 4 || size == 8) &&
        reg.bytes == size && value.width == 8 * size do
      throw "unsupported register write"
    return .setReg (← intern reg.backing) size value
  | "SET_FLAG", [.str name, rhs] | "SET_VAR_SSA", [.str name, rhs] =>
    let dst ← if op == "SET_FLAG" then do
        unless name == "cond:0" && size == 0 do throw "invalid flag write"
        intern name
      else ssaSlot name
    let value ← scalar env rhs
    unless value.width == scalarWidth size do throw "assignment width mismatch"
    return .set dst value
  | "STORE", [a, v] | "STORE_SSA", [a, _, _, v] | "SET_VAR_ALIASED", [a, _, _, v] =>
    let address ← if op == "SET_VAR_ALIASED" then stack a else scalar env a
    let value ← scalar env v
    unless address.width == 64 && value.width == 8 * size do throw "invalid store width"
    return .store size address value
  | _, _ => throw s!"unsupported instruction or wrong operand count for {op}"

private def terminator (env : ImportEnv) (j : Json) : DecodeM Exit := do
  let (op, size, args) ← unpack env j
  unless size == 0 do throw "invalid terminator size"
  match op, args with
  | "GOTO", [dst] => return .jump (← liftM (nat dst))
  | "IF", [cond, yes, no] =>
    let test ← scalar env cond
    unless test.width == 1 do throw "nonboolean condition"
    return .branch test (← liftM (nat yes)) (← liftM (nat no))
  | "RET", [arg] =>
    if env.tier == .llil then
      let ("POP", 8, []) ← unpack env arg | throw "expected POP.q return linkage"
      return .retPop (← intern "rax")
    let #[value] ← liftM (arr arg) | throw "expected a single return value"
    let result ← scalar env value
    unless result.width == 32 || result.width == 64 do throw "unsupported return width"
    return .ret result
  | "TAILCALL", [ptr] | "TAILCALL_SSA", [ptr, _, _, _] =>
    let ("CONST_PTR", 8, [addr]) ← unpack env ptr | throw "expected direct target"
    unless (← liftM (nat addr)) < 2^64 do throw "invalid tail target"
    let id ← liftM (target env ptr)
    let argv ← if env.tier == .llil then
        (["rdi", "rsi"].take (arity id)).mapM fun r => do return Scalar.read 64 (← intern r)
      else do
        let values ← liftM (arr (← liftM (atJ j 3)))
        values.toList.mapM (scalar env)
    unless argv.length == arity id && argv.all (·.width == 64) do throw "wrong tail signature"
    return .tail id (argv ++ [.read 64 (← intern "rsp")])
  | _, _ => throw s!"unsupported terminator or wrong operand count for {op}"

/-- Split the instruction tape in one forward pass. Jump targets and the
    instruction immediately following a terminator both start a new block. -/
private def tape (env : ImportEnv) (id : Nat) (code : Array Json) :
    DecodeM (List Nat × Array Basic) := do
  let params ← ((["rdi", "rsi"].take (arity id)) ++ ["rsp"]).mapM intern
  let mut targets := []
  for j in code do
    let (op, _) ← liftM (opSize j)
    if isTerminator op then
      targets := (← liftM (successors j)) ++ targets
  unless targets.all (· < code.size) do throw "target outside instruction tape"
  let mut blocks := #[]
  let mut label := 0
  let mut body := #[]
  for i in [:code.size] do
    let some j := code[i]? | throw "missing instruction"
    if i != label && targets.contains i then
      blocks := blocks.push (⟨label, [], body.toList, .jump i⟩ : Basic)
      label := i
      body := #[]
    if isTerminator (← liftM (opSize j)).1 then
      blocks := blocks.push ⟨label, [], body.toList, ← terminator env j⟩
      label := i + 1
      body := #[]
    else
      body := body.push (← instruction env j)
  unless !blocks.isEmpty && body.isEmpty do throw "missing final terminator"
  return (params, blocks)

/-- Reject alternative spellings such as "01" before numeric conversion can
    collapse two different object keys to the same CFG label. -/
private def checkLabels (obj : Json) : Except String Unit := do
  for (key, _) in ← items obj do
    unless key.toNat?.map toString == some key do throw s!"noncanonical label {key}"

/-- The JSON gives no width on a phi. Follow every input of a *read* phi
    back to its defining assignments or ABI arguments. Ignore cycles already
    visited, but require at least one concrete origin. Dead phis may transport
    undefined or mixed-width values without observing them. -/
private def checkWidths (blocks : Array SsaBlock) (params : Array Json) : Except String Unit := do
  let mut defs : Std.HashMap String Nat := {}
  for p in params do defs := defs.insert (← str p) 64
  let mut joins : Std.HashMap String (List String) := {}
  let mut edgeCount := 0
  for b in blocks do
    for (name, phi) in ← items b.phis do
      let inputs ← (← items phi).mapM fun (_, j) => str j
      joins := joins.insert name inputs
      edgeCount := edgeCount + inputs.length
    for j in b.body do
      let (op, size) ← opSize j
      if op == "SET_VAR_SSA" then
        defs := defs.insert (← str (← atJ j 2)) (scalarWidth size)
  for b in blocks do
    for stmt in b.body do
      checkNodes stmt fun op j => do
        unless op == "VAR_SSA" || op == "VAR_SSA_FIELD" do return
        let name ← str (← atJ j 2)
        let width := scalarWidth (← nat (← atJ j 1))
        let mut work := [name]
        let mut seen := []
        let mut concrete := false
        for _ in [:edgeCount + 1] do
          let x :: xs := work | break
          work := xs
          if seen.contains x then continue
          seen := x :: seen
          if let some inputs := joins[x]? then
            work := inputs ++ work
          else
            let some bits := defs[x]? | throw s!"unbound SSA input {x} for {name}"
            unless (if op == "VAR_SSA" then bits == width else bits >= width) do
              throw s!"SSA read width mismatch for {name} from {x}"
            concrete := true
        unless concrete && work.isEmpty do throw s!"unresolved SSA width for {name}"

/-- Memory versions are single-image annotations in this profile. Require
    exact phi shape, then check the current version at all reads, writes,
    joins and tail transfers before forgetting the annotations. -/
private def cfg (env : ImportEnv) (il : Json) : DecodeM (List Nat × Array Basic) := do
  let raw ← liftM (field il "blocks")
  liftM (checkLabels raw)
  let blocks ← liftM (readBlocks raw)
  for b in blocks do
    for (_, inputs) in ← liftM (items b.phis) do
      liftM (checkLabels inputs)
    if b.memPhi != .null then
      let #[_, inputs] ← liftM (arr b.memPhi) |
        throw "expected memory phi with version and predecessor map"
      liftM (checkLabels inputs)
  liftM (validateSSA blocks)
  let params ← liftM (arr (← liftM (field il "params")))
  let ids ← params.toList.mapM fun j => do
    let name ← liftM (str j)
    unless name.endsWith "#0" do throw "expected incoming SSA parameter"
    ssaSlot name
  liftM (checkWidths blocks params)
  let frame ← intern "rsp"
  let decoded ← blocks.mapM fun b => do
    let phis ← (← liftM (items b.phis)).mapM fun (name, incoming) => do
      let dst ← ssaSlot name
      let sources ← (← liftM (edges incoming)).mapM fun (label, j) => do
        return (label, ← ssaSlot (← liftM (str j)))
      return (⟨dst, sources⟩ : Phi)
    let some last := b.body.back? | throw "empty SSA block"
    let body ← b.body.pop.toList.mapM (instruction env)
    return (⟨b.label, phis, body, ← terminator env last⟩ : Basic)
  return (ids ++ [frame], decoded)

/-- Some dead phi inputs are incoming version-zero variables with no ABI
    binding. Propagate their undefined value until overwritten or observed. -/
private def checkDefinitions (fn : Routine) : Except String Unit := do
  let mut defs := []
  for block in fn.blocks do
    for phi in block.phis do
      defs := phi.dst :: defs
    for stmt in block.body do
      if let .set dst _ := stmt then defs := dst :: defs
  unless defs.eraseDups.length == defs.length do throw "duplicate SSA definition"
  for (name, i) in fn.names.toList.zipIdx do
    if name.contains '#' then
      let requiresDef := !name.endsWith "#0"
      unless defs.contains i == requiresDef do throw s!"wrong definition count for {name}"

def routine (env : ImportEnv) (id : Nat) (j : Json) : Except String Routine := do
  let parse ← if env.tier == .llil then do
      pure (tape env id (← arr (← field j "instructions")))
    else do
      pure (cfg env (← field j env.tier.name))
  let ((params, blocks), slots) ← parse.run #[]
  unless params.length == arity id + 1 && params.eraseDups == params do
    throw "invalid parameter list"
  let fn : Routine := ⟨params, slots, blocks⟩
  if env.tier != .llil then checkDefinitions fn
  return fn

end Decode

/-- Decode the selected export directly into the source language. This shares
    JSON primitives, ABI names, slot interning and memory-version validation
    with the importer but does not consult the imported program. -/
def decodeLift (tier : Tier) (root : Json) : Except String Lift := do
  let entries ← field root "functions"
  let env ← Decode.environment tier root entries
  let functions ← names.zipIdx.mapM fun (name, id) => do
    (Decode.routine env id (← field entries name)).mapError (s!"{tier.name}/{name}: " ++ ·)
  return ⟨functions⟩

end BnilVarint
