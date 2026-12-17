module

public import Lean

/-! Compare Neel Krishnaswami’s seventeenth pass with the public owners
of the SC forward and S4 declarations. See NOTICES/KrishnaswamiSSA. -/

open Lean

private def root := `Silmaril.SSA.KrishnaswamiForwardS4
private def ver := `SSA.V79f482db
private def indexed := `SSA.V85664de6
private def prior := `Silmaril.SSA.KrishnaswamiUnifForward
private def sound := `Silmaril.SSA.KrishnaswamiLiberalSound.Thread.PoolLazyFwd.Defs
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

private def auxiliary : List (Name × Name) :=
  [(`PoolLazyS4, `IsTake.match_1), (`PoolLazyS4, `IsTake._sparseCasesOn_1),
   (`PoolLazyS4, `IsTake._sparseCasesOn_2), (`PoolLazyFwd, `slotTblEnv.match_1),
   (`PoolLazyFwd, `slotTblEnv._sparseCasesOn_1), (`PoolLazyFwd, `TakesOut.match_1),
   (`PoolLazyFwd, `TakesOut._sparseCasesOn_1), (`PoolLazyFwd, `TakesOut._sparseCasesOn_2)]

-- The original files use legacy imports. Besides the API and data
-- auxiliaries, elaboration emits private names and these proof-only lemmas.
private def sourceInventory (env : Environment) (rows : Array (Name × Name × Name × String)) : IO Unit := do
  let mut expected : NameMap Name := {}
  let mut modules : NameHashSet := {}
  for (stem, n, _, _) in rows do
    expected := expected.insert n (source stem)
    modules := modules.insert (source stem)
  for (stem, k) in auxiliary do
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
            (pool ++ `slotTblEnv).isPrefixOf c.name && (k.startsWith "eq_" || k == "else_eq")) do
          throw <| IO.userError s!"Unmapped source declaration: {c.name}"
  unless found.size == expected.toList.length do throw <| IO.userError "Missing source declaration"

private def owners (env exports : Environment) (table : Array (Name × Name × Name × String)) : IO Unit := do
  let mut expected : NameMap Name := {}
  for (stem, orig, n, kind) in table do
    let owner :=
      if (`SSA.Ve4af7af9).isPrefixOf n then sound
      else if (`SSA.Vc314fd3e).isPrefixOf n then
        if orig == pool ++ `LibSt.noFree || orig == pool ++ `LzSt.noFree
        then prior ++ `Thread.PoolLazyFwd.Defs else prior ++ `Thread.PoolLazyFwd.Shared.Defs
      else if indexed.isPrefixOf n then
        root ++ `Labelled ++ stem ++ (if kind == "theorem" then `Thms else `Defs)
      else if kind == "theorem" then root ++ `Thread ++ stem ++ `Thms
      else if orig == pool ++ `FwdRunOk || orig == pool ++ `FwdMoveOk then
        root ++ `Thread ++ stem ++ `Defs
      else root ++ `Thread ++ stem ++ `Shared.Defs
    expected := expected.insert n owner
    unless exports.contains n do throw <| IO.userError s!"Missing public name {n}"
    if kind == "theorem" then
      let p := n.getPrefix ++ Name.mkSimple ("proof_" ++ n.getString!)
      let c ← get env n
      let v ← get env p
      unless c.isTheorem && v.isTheorem && !exports.contains p && c.levelParams == v.levelParams &&
          c.type == v.type && (c.value? true).map Expr.eta == some (mkConst p (v.levelParams.map Level.param)) do
        throw <| IO.userError s!"Incorrect proof reference {n}"
      expected := expected.insert p (owner.getPrefix.replacePrefix `Silmaril.SSA `Silmaril.Proofs.SSA)
  for (stem, k) in auxiliary do
    let (ns, owner) := if stem == `PoolLazyFwd then (`SSA.Ve4af7af9, sound)
      else (ver, root ++ `Thread.PoolLazyS4.Shared.Defs)
    expected := expected.insert (ns ++ `SC.Pool ++ k) owner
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
  if v.name.getString! == "_flat_ctor" || (pool ++ `TakeChain).isPrefixOf v.name ||
      (ver ++ `SC.Pool.TakeChain).isPrefixOf v.name then return v.value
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
      | "derived", .thmInfo v | "projection", .thmInfo v => encode f v.value
      | "theorem", .thmInfo _ => pure Json.null
      | _, _ => throw <| IO.userError s!"Wrong kind for {n}"
    IO.println (toJson (n, publicName, kind, c.levelParams, params c.type, ← encode f c.type, data)).compress

  for (_, k) in auxiliary do
    let n := pool ++ k
    let c ← get env (if orig then n else ren n)
    let value ← match c with
      | .defnInfo v => encode f v.value
      | .thmInfo _ => pure Json.null
      | _ => throw <| IO.userError s!"Bad auxiliary {k}"
    IO.println (toJson (n, c.levelParams, ← encode f c.type, value)).compress

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mode :: path :: tables := args | throw <| IO.userError "Expected mode and name tables"
  let mut history : NameMap Name := {}
  for earlier in tables do
    for line in (← IO.FS.lines earlier).toList.drop 1 do
      let [_, n, p, _] := line.splitOn "\t" | throw <| IO.userError line
      history := history.insert n.toName p.toName
  let mut rows := #[]
  for line in (← IO.FS.lines path).toList.drop 1 do
    let [stem, n, p, k] := line.splitOn "\t" | throw <| IO.userError line
    rows := rows.push (stem.toName, n.toName, p.toName, k)
  let labelled := rows.any fun row => indexed.isPrefixOf row.2.2.1
  unless rows.size == (if labelled then 94 else 89) && tables.length == 6 do
    throw <| IO.userError "Incomplete name tables"
  let first := root ++ `Thread.PoolLazyS4.Thms
  let second := root ++ `Labelled.PoolLazyS4.Thms
  let order := #[first, second, root ++ `Thms, sound, prior ++ `Thms]
  let mods ← match mode with
    | "source" => pure (#[`PoolLazyS4, `PoolLazyFwdStart].map source)
    | "port" => pure order
    | "reverse" => pure #[prior ++ `Thms, sound, second, first, root ++ `Thms]
    | _ => throw <| IO.userError mode
  let imports := mods.map fun n => ({module := n} : Import)
  let env ← importModules imports {} (level := .private)
  let orig := mode == "source"
  if orig then sourceInventory env rows
  else
    owners env (← importModules imports {} (level := .exported)) rows
    let (branch, version, other) := if labelled then (second, indexed, ver) else (first, ver, indexed)
    let isolated ← importModules #[{module := branch}] {} (level := .private)
    for k in [`SC.Pool.FwdRunOk, `SC.Pool.FwdMoveOk] do
      unless isolated.contains (version ++ k) && !isolated.contains (other ++ k) do
        throw <| IO.userError s!"Wrong version of {k} in {branch}"
  dump env history orig rows
