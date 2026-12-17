module

public import Lean

/-! Independent comparison of Neel Krishnaswami's liberal soundness and forward
interfaces at e4af7af9. Uses the forward edition's structural export format. -/

open Lean

private def root := `Silmaril.SSA.KrishnaswamiLiberalSound
private def ver := `SSA.Ve4af7af9
private def prior := `Silmaril.SSA.KrishnaswamiUnifForward
private def pool := `SSA.SC.Pool

private def source (stem : Name) : Name :=
  `SSA.SC.Thread ++ stem

private def rename (names : NameMap Name) (n : Name) : Name := Id.run do
  if n == `Inter.inter then return `Min.min
  if n == `Finset.instInter then return `Finset.instMin
  if n == `Union.union then return `Max.max
  if n == `Finset.instUnion then return `Finset.instMax
  if let some m := names.find? n then return m
  if !pool.isPrefixOf n then return n
  -- Generated auxiliaries belong to the longest mapped prefix.
  let mut parent := n.getPrefix
  while parent != pool && !parent.isAnonymous do
    if let some m := names.find? parent then return n.replacePrefix parent m
    parent := parent.getPrefix
  for key in [`LibSt, `LbThr, `Env.liberal, `Env.liberalMulAction, `stripTok, `markHeld,
      `Env.late, `Env.lateMulAction, `Env.Conf, `TokSame, `SHist, `Script, `Env.script] do
    if (pool ++ key).isPrefixOf n then return n
  return n.replacePrefix pool `SSA.Pool

private def get (e : Environment) (n : Name) : IO ConstantInfo :=
  match e.find? n with
  | some c => pure c
  | none => throw <| IO.userError s!"Missing {n}"

private def proofOf (n : Name) := n.getPrefix ++ Name.mkSimple ("proof_" ++ n.getString!)

private def auxiliary : List Name :=
  [`slotTblEnv.match_1, `slotTblEnv._sparseCasesOn_1, `TakesOut.match_1,
   `TakesOut._sparseCasesOn_1, `TakesOut._sparseCasesOn_2]

private def generated (c : ConstantInfo) : Bool :=
  let k := c.name.getString!
  c.isTheorem && (k == "congr_simp" || k == "else_eq" ||
    ["eq_", "congr_eq_", "hcongr_", "_simp_", "_proof_"].any fun pre =>
      k.startsWith pre && (k.drop pre.length).toString.toNat?.isSome)

-- Reject unlisted public declarations in the author files. Only proof-only
-- compiler auxiliaries and file-private names fall outside the comparison.
private def sourceInventory (env : Environment) (rows : Array (Name × Name × Name × String)) : IO Unit := do
  let mut expected : NameMap Name := {}
  let mut modules : NameHashSet := {}
  for (stem, n, _, _) in rows do
    expected := expected.insert n (source stem)
    modules := modules.insert (source stem)
  for k in auxiliary do
    expected := expected.insert (pool ++ k) (source `PoolLazyFwd)
  let mut found : NameHashSet := {}
  for mod in env.header.modules, data in env.header.moduleData do
    unless modules.contains mod.module do continue
    for c in data.constants do
      if let some owner := expected.find? c.name then
        unless mod.module == owner && !found.contains c.name do
          throw <| IO.userError s!"Wrong or duplicate source owner: {c.name}"
        found := found.insert c.name
      else unless isPrivateName c.name || generated c do
        throw <| IO.userError s!"Unmapped source declaration: {c.name}"
  unless found.size == expected.toList.length do throw <| IO.userError "Missing source declaration"

-- Lean 4.34 can export the original declarations but has no BEq ConstantInfo.
-- Require the full record comparison in both Silmaril modes. Fail closed there
-- if the compiler cannot supply it.
private def recordEquality? : Option (BEq ConstantInfo) := by
  first | exact some inferInstance | exact none

private def owners [BEq ConstantInfo] (env exports : Environment)
    (table : Array (Name × Name × Name × String)) : IO Unit := do
  let mut expected : NameMap Name := {}
  let earlier ← importModules #[{module := prior ++ `Thms}] {} (level := .private)
  for (stem, _, n, kind) in table do
    unless ver.isPrefixOf n do
      let some k := earlier.getModuleIdxFor? n | throw <| IO.userError s!"Missing earlier {n}"
      unless (← get earlier n) == (← get env n) do throw <| IO.userError s!"Changed {n}"
      expected := expected.insert n earlier.header.moduleNames[k]!
      continue
    let owner := root ++ `Thread ++ stem ++ (if kind == "theorem" then `Thms else `Defs)
    expected := expected.insert n owner
  let mut forwards := 0
  for (n, m) in expected.toList do
    unless exports.contains n do throw <| IO.userError s!"Missing public name {n}"
    unless ver.isPrefixOf n && m.getString! == "Thms" do continue
    let c ← get env n
    let p := proofOf n
    let v ← get env p
    unless c.isTheorem && v.isTheorem && !exports.contains p && c.levelParams == v.levelParams &&
        c.type == v.type && (c.value? true).map Expr.eta == some (mkConst p (v.levelParams.map Level.param)) do
      throw <| IO.userError s!"Incorrect proof reference {n}"
    let impl := m.getPrefix
    expected := expected.insert p (impl.replacePrefix `Silmaril.SSA `Silmaril.Proofs.SSA)
    forwards := forwards + 1
  unless forwards == 54 do throw <| IO.userError s!"Incomplete proof inventory ({forwards})"
  for k in auxiliary do
    expected := expected.insert (ver ++ `SC.Pool ++ k) (root ++ `Thread.PoolLazyFwd.Defs)
  let mut found : NameHashSet := {}
  for mod in env.header.modules, data in env.header.moduleData do
    for c in data.constants do
      if let some owner := expected.find? c.name then
        unless mod.module == owner && !found.contains c.name do
          throw <| IO.userError s!"Wrong or duplicate owner for {c.name}"
        found := found.insert c.name
      else if root.isPrefixOf mod.module && !isPrivateName c.name && !generated c then
        throw <| IO.userError s!"Unmapped public declaration: {c.name}"
  unless found.size == expected.toList.length do throw <| IO.userError "Missing owner"

private instance : ToJson LMVarId := ⟨fun _ => .null⟩
deriving instance ToJson for Level, Literal, BinderInfo

private partial def encode (f : Name → Name) (e : Expr) : IO Json := do
  let node (tag : String) (data : Array Json) := Json.arr (#[toJson tag] ++ data)
  match e with
  | .bvar i => return node "var" #[toJson i]
  | .const n us => return node "const" #[toJson (f n), toJson us]
  | .sort u => return node "sort" #[toJson u]
  | .proj n i a => return node "proj" #[toJson (f n), toJson i, ← encode f a]
  | .app a b => return node "app" #[← encode f a, ← encode f b]
  | .lit l => return node "lit" #[toJson l]
  | .forallE _ a b k => return node "pi" #[toJson k, ← encode f a, ← encode f b]
  | .lam _ a b k => return node "lam" #[toJson k, ← encode f a, ← encode f b]
  | .letE _ a v b d => return node "let" #[toJson d, ← encode f a, ← encode f v, ← encode f b]
  | .mdata _ x => encode f x
  | _ => throw <| IO.userError "Not a closed term"

private def params : Expr → List Name
  | .forallE n _ b _ => n.eraseMacroScopes :: params b
  | _ => []

-- Lean 4.34 applies the recursor. The pinned nightly projects the fields.
-- Compare both eliminators to a common, type-checked recursor application.
private def bind (ty body : Expr) : Expr :=
  match ty with
  | .forallE n a b k => .lam n a (bind b body) k
  | _ => body

private def eliminator (env : Environment) (v : DefinitionVal) : IO Expr := do
  if v.name.getString! == "_flat_ctor" then return v.value
  let arity := (params v.type).length
  let args := (List.range arity).reverse.dropLast.dropLast ++ [0, 1]
  let recursor := mkConst (v.name.getPrefix ++ `rec) (v.levelParams.map Level.param)
  let value := bind v.type (mkAppN recursor (args.map mkBVar).toArray)
  let .ok ty := Kernel.check env {} value
    | throw <| IO.userError s!"Ill-typed eliminator for {v.name}"
  unless Kernel.isDefEqGuarded env {} ty v.type && Kernel.isDefEqGuarded env {} value v.value do
    throw <| IO.userError s!"Unexpected eliminator for {v.name}"
  return value

private def dump (env : Environment) (history : NameMap Name) (orig : Bool) (rows : Array (Name × Name × Name × String)) : IO Unit := do
  let mut names := history
  for (_, n, p, _) in rows do names := names.insert n p
  let ren := rename names
  let f := if orig then ren else id
  for (stem, n, publicName, kind) in rows do
    let c ← get env (if orig then n else publicName)
    if orig && env.getModuleIdxFor? n != env.getModuleIdx? (source stem) then
      throw <| IO.userError s!"Unexpected source owner for {n}"
    let data ← match kind, c with
      | "structure", .inductInfo v | "inductive", .inductInfo v =>
        pure <| toJson (v.numParams, v.numIndices, v.ctors.map f)
      | "ctor", .ctorInfo v => pure <| toJson (f v.induct, v.cidx, v.numParams, v.numFields)
      | "rec", .recInfo v => do
        let rules ← v.rules.mapM fun r => do return toJson (f r.ctor, r.nfields, ← encode f r.rhs)
        pure <| toJson (v.numParams, v.numIndices, v.numMotives, v.numMinors, rules)
      | "helper", .defnInfo v => do encode f (← eliminator env v)
      | "def", .defnInfo v | "abbrev", .defnInfo v | "instance", .defnInfo v => encode f v.value
      | "projection", .thmInfo v => encode f v.value
      | "theorem", .thmInfo _ => pure Json.null
      | _, _ => throw <| IO.userError s!"Wrong kind for {n}"
    IO.println (toJson (n, publicName, kind, c.levelParams, params c.type, ← encode f c.type, data)).compress

  for k in auxiliary do
    let n := pool ++ k
    let c ← get env (if orig then n else ren n)
    let value ← match c with
      | .defnInfo v => encode f v.value
      | .thmInfo _ => pure Json.null
      | _ => throw <| IO.userError s!"Bad auxiliary {k}"
    IO.println (toJson (n, c.levelParams, ← encode f c.type, value)).compress

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [mode, path, ok, start, join, count, fwd] := args | throw <| IO.userError "Expected mode and six name tables"
  let mut history : NameMap Name := {}
  for earlier in [ok, start, join, count, fwd] do
    for line in (← IO.FS.lines earlier).toList.drop 1 do
      let [_, n, p, _] := line.splitOn "\t" | throw <| IO.userError line
      history := history.insert n.toName p.toName
  let mut rows := #[]
  for line in (← IO.FS.lines path).toList.drop 1 do
    let [stem, n, p, k] := line.splitOn "\t" | throw <| IO.userError line
    rows := rows.push (stem.toName, n.toName, p.toName, k)
  unless rows.size == 139 && history.toList.length == 719 do
    throw <| IO.userError "Incomplete name tables"
  let order := #[prior ++ `Thms, root ++ `Thms, `Silmaril.SSA.GuardedLiberalJoin.Detach.Thms]
  let mods ← match mode with
    | "source" => pure <| #[`PoolLiberalSound, `PoolLazyFwdStart].map source
    | "port" => pure order
    | "reverse" => pure order.reverse
    | _ => throw <| IO.userError mode
  let imports := mods.map fun n => ({module := n} : Import)
  let env ← importModules imports {} (level := .private)
  let orig := mode == "source"
  if orig then
    sourceInventory env rows
  else
    let some cmp := recordEquality?
      | throw <| IO.userError "Port owner check requires BEq ConstantInfo"
    @owners cmp env (← importModules imports {} (level := .exported)) rows
    let isolated ← importModules #[{module := root ++ `Thms}] {} (level := .private)
    for m in isolated.header.modules do
      unless !(`Silmaril.SSA.GuardedLiberalJoin).isPrefixOf m.module &&
          !(`Silmaril.SSA.LiberalJoinCounterexample).isPrefixOf m.module do
        throw <| IO.userError s!"Unexpected client import {m.module}"
    for (_, _, n, _) in rows do
      unless isolated.contains n do throw <| IO.userError s!"Isolated topic misses {n}"
  dump env history orig rows
