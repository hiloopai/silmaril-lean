module

public import Lean

/-! Structural audit of Neel Krishnaswami's PoolLazy at 93091d3d. Run in either
project. The term encoding follows the PoolLiberal comparison. -/

open Lean

private def old := `Silmaril.SSA.KrishnaswamiUnifPrefix.Thread.PoolLazy
private def root := `Silmaril.SSA.KrishnaswamiPoolLazySeen
private def ver := `SSA.V93091d3d.SC.Pool
private def pool := `SSA.SC.Pool
private def source := `SSA.SC.Thread.PoolLazy

private def rename (n : Name) : Name := Id.run do
  if n == `Union.union then return `Max.max
  if n == `Finset.instUnion then return `Finset.instMax
  if !pool.isPrefixOf n then return n
  for key in [`LzSt, `LzThr, `LzPub, `LzBd, `Env.rest, `Env.restMulAction, `Env.lazy,
      `Env.lazyMulAction, `Env.Named.rest, `Env.Named.lazy, `Env.Conf.rest, `Env.Conf.lazy,
      `rest_part_start] do
    if (pool ++ key).isPrefixOf n then return n.replacePrefix pool ver
  for key in [`PrivExt, `markHeld, `markHeld_smul, `markHeld_empty, `FMap.smul_mapOn,
      `FMap.mapOn_empty, `FinPerm.apply_swap, `FinPerm.mul_swap_conj, `stripTok, `Env.late,
      `Env.lateMulAction, `Env.Conf] do
    if (pool ++ key).isPrefixOf n then return n
  return n.replacePrefix pool `SSA.Pool

private def get (e : Environment) (n : Name) : IO ConstantInfo :=
  match e.find? n with
  | some c => pure c
  | none => throw <| IO.userError s!"Missing {n}"

private def proofOf (n : Name) := n.getPrefix ++ Name.mkSimple ("proof_" ++ n.getString!)

private def owners (env exports : Environment) (table : Array (Name × Name × String)) : IO Unit := do
  let mut expected : NameMap Name := {}
  for (src, n, kind) in table do
    let mod := if ver.isPrefixOf n then root ++ `Thread.PoolLazy else old
    let split := kind == "theorem" && n != ver ++ `LzSt.smul_def
    let suffix := if split then `Thms else `Defs
    expected := expected.insert n (mod ++ suffix)
    if src != n then
      if [`LzSt.seen, `LzSt.seen_subset, `LzBd.one_not_seen].any (fun k => src == pool ++ k) then
        if env.contains src then throw <| IO.userError s!"New declaration in historical namespace {src}"
      else
        expected := expected.insert src (old ++ suffix)
  for mod in env.header.modules, data in env.header.moduleData do
    if (root ++ `Comparison).isPrefixOf mod.module then
      for c in data.constants do
        if ver.isPrefixOf c.name && !c.name.isInternal then
          expected := expected.insert c.name mod.module
  let mut forwards := 0
  for (n, m) in expected.toList do
    unless exports.contains n do throw <| IO.userError s!"Missing public name {n}"
    unless m.getString! == "Thms" do continue
    let c ← get env n
    let p := proofOf n
    let v ← get env p
    unless c.isTheorem && v.isTheorem && !exports.contains p && c.levelParams == v.levelParams &&
        c.type == v.type && (c.value? true).map Expr.eta == some (mkConst p (v.levelParams.map Level.param)) do
      throw <| IO.userError s!"Incorrect proof reference {n}"
    expected := expected.insert p (m.getPrefix.replacePrefix `Silmaril.SSA `Silmaril.Proofs.SSA)
    forwards := forwards + 1
  unless forwards == 65 do throw <| IO.userError s!"Incomplete proof inventory ({forwards})"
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

private def lifted := [`SSA.FMap.mapOn._proof_1, `SSA.SC.Pool.LzSt.instMulAction._proof_1,
  `SSA.SC.Pool.LzSt.instMulAction._proof_2]

-- The module compiler eta-expands these proof fields. Contract just
-- applications of the three named proofs, whose types we also export.
private def contractFields (e : Expr) : Expr :=
  e.replace fun a =>
    if a.isLambda && (a.eta.getAppFn.constName?.any fun n => lifted.contains (n.replacePrefix ver pool))
    then some a.eta else none

private def dump (env : Environment) (orig : Bool) (rows : Array (Name × Name × String)) : IO Unit := do
  let f := if orig then rename else id
  for (n, publicName, kind) in rows do
    let c ← get env (if orig then n else publicName)
    if orig && env.getModuleIdxFor? n != env.getModuleIdx? source then
      throw <| IO.userError s!"Unexpected source owner for {n}"
    let data ← match kind, c with
      | "structure", .inductInfo v | "inductive", .inductInfo v =>
        pure <| toJson (v.numParams, v.numIndices, v.ctors.map f)
      | "ctor", .ctorInfo v => pure <| toJson (f v.induct, v.cidx, v.numParams, v.numFields)
      | "rec", .recInfo v => do
        let rules ← v.rules.mapM fun r => do return toJson (f r.ctor, r.nfields, ← encode f r.rhs)
        pure <| toJson (v.numParams, v.numIndices, v.numMotives, v.numMinors, rules)
      | "def", .defnInfo v | "instance", .defnInfo v | "projection", .defnInfo v =>
        encode f (contractFields v.value)
      | "theorem", .thmInfo v =>
        if n == pool ++ `LzSt.smul_def then encode f v.value else pure Json.null
      | _, _ => throw <| IO.userError s!"Wrong kind for {n}"
    IO.println (toJson (n, publicName, kind, c.levelParams, params c.type, ← encode f c.type, data)).compress
  for n in lifted do
    let c ← get env (if orig then n else rename n)
    IO.println (toJson (n, c.levelParams, ← encode f c.type)).compress

public def main (argv : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [mode, path] := argv | throw <| IO.userError "Expected source, port or reverse and a name table"
  let mut rows := #[]
  for line in (← IO.FS.lines path).toList.drop 1 do
    let [n, m, kind] := line.splitOn "\t" | throw <| IO.userError line
    unless rename n.toName == m.toName do throw <| IO.userError s!"Bad mapping for {n}"
    rows := rows.push (n.toName, m.toName, kind)
  unless rows.size == 67 do throw <| IO.userError "Incomplete inventory"
  let mods ← match mode with
    | "source" => pure #[source]
    | "port" => pure #[root ++ `Thms, old ++ `Thms]
    | "reverse" => pure #[old ++ `Thms, root ++ `Thms]
    | _ => throw <| IO.userError mode
  let imports := mods.map fun n => ({module := n} : Import)
  let env ← importModules imports {} (level := .private)
  unless mode == "source" do
    owners env (← importModules imports {} (level := .exported)) rows
  dump env (mode == "source") rows
