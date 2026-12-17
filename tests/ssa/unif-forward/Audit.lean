module

public import Lean

/-! Compare Neel Krishnaswami's SC forward and finite-run modules at c314fd3e with
their public owners, including the generated fields and eliminators. -/

open Lean

private def root := `Silmaril.SSA.KrishnaswamiUnifForward
private def early := `SSA.V9a240ab8
private def ver := `SSA.Vc314fd3e
private def prior := `Silmaril.SSA.KrishnaswamiUnifCounting.Thms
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

private def auxiliary (tight : Bool) : List (Name × Name) :=
  [(`PoolSidesPE, `TakesPool.match_1), (`PoolSidesPE, `TakesPool._sparseCasesOn_1),
    (`PoolSidesPE, `TakesPool._sparseCasesOn_2)] ++
  if tight then [(`PoolTight, `Env.tightMulAction._aux_1), (`PoolTight, `Env.tightMulAction._proof_3),
    (`PoolTight, `Env.tightMulAction._proof_4)] else []

-- The original files use legacy imports. Besides the API and data
-- auxiliaries, elaboration emits private names and these proof-only lemmas.
private def sourceInventory (env : Environment) (rows : Array (Name × Name × Name × String)) : IO Unit := do
  let mut expected : NameMap Name := {}
  let mut modules : NameHashSet := {}
  for (stem, n, _, _) in rows do
    expected := expected.insert n (source stem)
    modules := modules.insert (source stem)
  for (stem, k) in auxiliary (modules.contains (source `PoolTight)) do
    expected := expected.insert (pool ++ k) (source stem)
  let mut found : NameHashSet := {}
  for mod in env.header.modules, data in env.header.moduleData do
    unless modules.contains mod.module do continue
    for c in data.constants do
      if let some owner := expected.find? c.name then
        unless mod.module == owner && !found.contains c.name do
          throw <| IO.userError s!"Wrong or duplicate source owner: {c.name}"
        found := found.insert c.name
      else if !isPrivateName c.name then
        let k := c.name.getString!
        unless c.isTheorem && (k.startsWith "_simp_" || k == "congr_simp" ||
            (pool ++ `Lbl.adj).isPrefixOf c.name && (k.startsWith "eq_" || k == "else_eq")) do
          throw <| IO.userError s!"Unmapped source declaration: {c.name}"
  unless found.size == expected.toList.length do throw <| IO.userError "Missing source declaration"

private def owners (env exports : Environment) (table : Array (Name × Name × Name × String)) : IO Unit := do
  let mut expected : NameMap Name := {}
  let shared := [`RoundPool, `Env.goOn, `Env.goOnMulAction, `CopyKept, `FwdHyp]
  for (stem, orig, n, kind) in table do
    let owner :=
      if early.isPrefixOf n then root ++ `Historical.PoolLazyFwd.Defs
      else if shared.any (fun k => (pool ++ k).isPrefixOf orig) then root ++ `Thread.PoolLazyFwd.Shared.Defs
      else root ++ `Thread ++ stem ++ (if kind == "theorem" then `Thms else `Defs)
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
  let tight := table.any (·.1 == `PoolTight)
  unless forwards == (if tight then 18 else 0) do
    throw <| IO.userError s!"Incomplete proof inventory ({forwards})"
  for (stem, k) in auxiliary tight do
    expected := expected.insert (ver ++ `SC.Pool ++ k) (root ++ `Thread ++ stem ++ `Defs)
  let mut found : NameHashSet := {}
  for mod in env.header.modules, data in env.header.moduleData do
    for c in data.constants do
      if let some owner := expected.find? c.name then
        unless mod.module == owner && !found.contains c.name do
          throw <| IO.userError s!"Wrong or duplicate owner for {c.name}"
        found := found.insert c.name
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

  for (_, k) in auxiliary (rows.any (·.1 == `PoolTight)) do
    let n := pool ++ k
    let c ← get env (if orig then n else ren n)
    let value ← match c with
      | .defnInfo v => encode f v.value
      | .thmInfo _ => pure Json.null
      | _ => throw <| IO.userError s!"Bad auxiliary {k}"
    IO.println (toJson (n, c.levelParams, ← encode f c.type, value)).compress

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [mode, path, ok, start, join, count] := args | throw <| IO.userError "Expected mode and five name tables"
  let mut history : NameMap Name := {}
  for earlier in [ok, start, join, count] do
    for line in (← IO.FS.lines earlier).toList.drop 1 do
      let [_, n, p, _] := line.splitOn "\t" | throw <| IO.userError line
      history := history.insert n.toName p.toName
  let mut rows := #[]
  for line in (← IO.FS.lines path).toList.drop 1 do
    let [stem, n, p, k] := line.splitOn "\t" | throw <| IO.userError line
    rows := rows.push (stem.toName, n.toName, p.toName, k)
  let old := rows.any fun row => early.isPrefixOf row.2.2.1
  unless rows.size == (if old then 86 else 113) && history.toList.length == 606 do
    throw <| IO.userError "Incomplete name tables"
  let earlier := root ++ `Historical.PoolLazyFwd.Thms
  let latest := root ++ `Thread.PoolLazyFwd.Thms
  let order := #[earlier, latest, root ++ `Thms, prior]
  let mods ← match mode with
    | "source" => pure <| (if old then #[`PoolLazyFwd, `PoolSidesPE]
        else #[`PoolLazyBackReach, `PoolLazyFwdStart, `PoolLazyPreKeep, `PoolSidesPE, `PoolTight]).map source
    | "port" => pure order
    | "reverse" => pure #[prior, latest, earlier, root ++ `Thms]
    | _ => throw <| IO.userError mode
  let imports := mods.map fun n => ({module := n} : Import)
  let env ← importModules imports {} (level := .private)
  let orig := mode == "source"
  if orig then
    sourceInventory env rows
  else
    owners env (← importModules imports {} (level := .exported)) rows
    let branch := if old then earlier else latest
    let isolated ← importModules #[{module := branch}] {} (level := .private)
    let absent := (if old then ver else early) ++ `SC.Pool.FwdAt
    if isolated.contains absent then throw <| IO.userError s!"{branch} imports {absent}"
    for (stem, _, n, _) in rows do
      if stem == `PoolLazyFwd && !isolated.contains n then
        throw <| IO.userError s!"{branch} misses {n}"
  dump env history orig rows
