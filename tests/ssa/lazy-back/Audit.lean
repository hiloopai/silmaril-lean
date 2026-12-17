module

public import Lean

/-! Structural audit of Neel Krishnaswami's SC backward relation at 2a3fbcd1. Run in either
project. The term encoding follows the eleventh-pass PoolLazy comparison. -/

open Lean

private def old := `Silmaril.SSA.KrishnaswamiUnifPrefix.Thread.PoolLazy
private def prior := `Silmaril.SSA.KrishnaswamiPoolLazySeen
private def root := `Silmaril.SSA.KrishnaswamiPoolLazyBack
private def ver := `SSA.V2a3fbcd1.SC.Pool
private def pool := `SSA.SC.Pool
private def source := `SSA.SC.Thread

private def rename (names : NameMap Name) (n : Name) : Name := Id.run do
  if n == `Union.union then return `Max.max
  if n == `Finset.instUnion then return `Finset.instMax
  if !pool.isPrefixOf n then return n
  if let some m := names.find? n then return m
  for key in [`LzSt, `LzThr, `LzPub, `LzBd, `OwnKind, `BkGh, `BkStep, `lzOf,
      `Env.lazyMulAction, `Env.restMulAction] do
    if (pool ++ key).isPrefixOf n then return n.replacePrefix pool ver
  for key in [`LibSt, `Env.liberal, `Env.liberalMulAction, `stripTok, `Env.late,
      `Env.lateMulAction, `Env.Conf] do
    if (pool ++ key).isPrefixOf n then return n
  return n.replacePrefix pool `SSA.Pool

private def get (e : Environment) (n : Name) : IO ConstantInfo :=
  match e.find? n with
  | some c => pure c
  | none => throw <| IO.userError s!"Missing {n}"

private def proofOf (n : Name) := n.getPrefix ++ Name.mkSimple ("proof_" ++ n.getString!)

private def owners (env exports : Environment) (table : Array (Name × Name × Name × String)) : IO Unit := do
  let mut expected : NameMap Name := {}
  for (stem, _, n, kind) in table do
    let mod := if ver.isPrefixOf n then root ++ `Thread ++ stem else old
    let split := kind == "theorem" && n != ver ++ `LzSt.smul_def
    let suffix := if split then `Thms else `Defs
    expected := expected.insert n (mod ++ suffix)
  for k in [`PrivExt, `PrivExt.smul, `LzPub.gone] do
    unless exports.contains (pool ++ k) && !env.contains (ver ++ k) do
      throw <| IO.userError s!"Historical-only name {k}"
  unless exports.contains `SSA.V93091d3d.SC.Pool.LzPub.gone do
    throw <| IO.userError "Missing eleventh-pass publication"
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
  unless forwards == 51 do throw <| IO.userError s!"Incomplete proof inventory ({forwards})"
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

private def dump (env : Environment) (orig : Bool) (rows : Array (Name × Name × Name × String)) : IO Unit := do
  let mut names : NameMap Name := {}
  for (_, n, p, _) in rows do names := names.insert n p
  let ren := rename names
  let f := if orig then ren else id
  for (stem, n, publicName, kind) in rows do
    let c ← get env (if orig then n else publicName)
    if orig && env.getModuleIdxFor? n != env.getModuleIdx? (source ++ stem) then
      throw <| IO.userError s!"Unexpected source owner for {n}"
    let data ← match kind, c with
      | "structure", .inductInfo v | "inductive", .inductInfo v =>
        pure <| toJson (v.numParams, v.numIndices, v.ctors.map f)
      | "ctor", .ctorInfo v => pure <| toJson (f v.induct, v.cidx, v.numParams, v.numFields)
      | "rec", .recInfo v => do
        let rules ← v.rules.mapM fun r => do return toJson (f r.ctor, r.nfields, ← encode f r.rhs)
        pure <| toJson (v.numParams, v.numIndices, v.numMotives, v.numMinors, rules)
      | "abbrev", .defnInfo v | "def", .defnInfo v | "instance", .defnInfo v | "projection", .defnInfo v =>
        encode f (contractFields v.value)
      | "projection", .thmInfo v => encode f v.value
      | "theorem", .thmInfo v =>
        if n == pool ++ `LzSt.smul_def then encode f v.value else pure Json.null
      | _, _ => throw <| IO.userError s!"Wrong kind for {n}"
    IO.println (toJson (n, publicName, kind, c.levelParams, params c.type, ← encode f c.type, data)).compress
  let aux := [`Env.lazyMulAction._aux_1, `Env.lazyMulAction._proof_3, `Env.lazyMulAction._proof_4,
    `Env.restMulAction._aux_1, `Env.restMulAction._proof_3, `Env.restMulAction._proof_4, `lzOf.match_1]
  for n in lifted ++ aux.map (pool ++ ·) do
    let c ← get env (if orig then n else ren n)
    let value ← match c with
      | .defnInfo v => encode f v.value
      | .thmInfo _ => pure Json.null
      | _ => throw <| IO.userError s!"Bad auxiliary {n}"
    IO.println (toJson (n, c.levelParams, ← encode f c.type, value)).compress

public def main (argv : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [mode, path] := argv | throw <| IO.userError "Expected source, port or reverse and a name table"
  let mut rows := #[]
  for line in (← IO.FS.lines path).toList.drop 1 do
    let [stem, n, m, kind] := line.splitOn "\t" | throw <| IO.userError line
    rows := rows.push (stem.toName, n.toName, m.toName, kind)
  unless rows.size == 177 do throw <| IO.userError "Incomplete inventory"
  let mods ← match mode with
    | "source" => pure #[source ++ `PoolLazyBackPub, source ++ `PoolLazyBackRun]
    | "port" => pure #[root ++ `Thms, prior ++ `Thms, old ++ `Thms]
    | "reverse" => pure #[old ++ `Thms, prior ++ `Thms, root ++ `Thms]
    | _ => throw <| IO.userError mode
  let imports := mods.map fun n => ({module := n} : Import)
  let env ← importModules imports {} (level := .private)
  unless mode == "source" do
    owners env (← importModules imports {} (level := .exported)) rows
  dump env (mode == "source") rows
