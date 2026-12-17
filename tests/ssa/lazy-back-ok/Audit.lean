module

public import Lean

/-! Structural audit of Neel Krishnaswami's SC backward relation at 292a0645. Run in either
project. The term encoding follows the eleventh-pass PoolLazy comparison. -/

open Lean

private def old := `Silmaril.SSA.KrishnaswamiUnifPrefix.Thread.PoolLazy
private def prior := `Silmaril.SSA.KrishnaswamiPoolLazySeen
private def older := `Silmaril.SSA.KrishnaswamiPoolLazyBack
private def inv := `Silmaril.SSA.KrishnaswamiPoolLazyInv
private def root := `Silmaril.SSA.KrishnaswamiLazyBackOk
private def thirteen := `Silmaril.SSA.KrishnaswamiPoolLazyBack13
private def invVer := `SSA.V4648594c.SC.Pool
private def ver := `SSA.V292a0645.SC.Pool
private def previous := `SSA.V35c1ddb8.SC.Pool
private def oldVer := `SSA.V2a3fbcd1.SC.Pool
private def pool := `SSA.SC.Pool
private def source := `SSA.SC.Thread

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
      `Env.late, `Env.lateMulAction, `Env.Conf, `TokSame] do
    if (pool ++ key).isPrefixOf n then return n
  return n.replacePrefix pool `SSA.Pool

private def get (e : Environment) (n : Name) : IO ConstantInfo :=
  match e.find? n with
  | some c => pure c
  | none => throw <| IO.userError s!"Missing {n}"

private def proofOf (n : Name) := n.getPrefix ++ Name.mkSimple ("proof_" ++ n.getString!)

private def owners (history : NameMap Name) (env exports : Environment) (table : Array (Name × Name × Name × String)) : IO Unit := do
  let mut expected : NameMap Name := {}
  for (stem, _, n, kind) in table do
    let place := (history.find? n).getD stem
    let mod :=
      if oldVer.isPrefixOf n then
        older ++ `Thread ++ (if place == `PoolLazyBackLem then `PoolLazyBackPub else place)
      else if (`SSA.V35c1ddb8).isPrefixOf n then thirteen ++ `Thread ++ place
      else if invVer.isPrefixOf n then inv ++ `Thread ++ place
      else if ver.isPrefixOf n then root ++ `Thread ++ stem
      else old
    let split := kind == "theorem" && n != oldVer ++ `LzSt.smul_def
    expected := expected.insert n (mod ++ (if split then `Thms else `Defs))
  unless exports.contains (oldVer ++ `LzBack.mono_D) && !env.contains (ver ++ `LzBack.mono_D) do
    throw <| IO.userError "Wrong owner for historical monotonicity"
  for key in [`BackInv.pcIn, `BackInv.rtIn, `BackInv.rtOut, `BackInv.tsThr, `BackInv.tsLkIn,
      `BackInv.tsThIn] do
    unless exports.contains (previous ++ key) && !env.contains (ver ++ key) do
      throw <| IO.userError s!"Incorrect ownership of historical field {key}"
  unless exports.contains (oldVer ++ `BkGh.rt) && !env.contains (ver ++ `BkGh.rt) do
    throw <| IO.userError "Incorrect ownership of historical roots"
  expected := expected.insert (ver ++ `Comparison.rest_iff) (root ++ `Thms)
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
    let place := if n == ver ++ `Comparison.rest_iff then root ++ `Comparison else m.getPrefix
    expected := expected.insert p (place.replacePrefix `Silmaril.SSA `Silmaril.Proofs.SSA)
    forwards := forwards + 1
  unless forwards == 135 do throw <| IO.userError s!"Incomplete proof inventory ({forwards})"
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

-- Two compilers lift proofs of disequality in a different order. Encode these
-- theorem references by their instantiated propositions, preserving all other
-- constants in the decision procedure.
private def expandNot (type : Expr) : Expr :=
  type.replace fun
    | .app (.const `Not _) p => some <| .forallE .anonymous p (mkConst `False) .default
    | _ => none

private def liftTypes (env : Environment) (parent : Name) (e : Expr) : Expr :=
  e.replace fun
    | .const n us =>
      if n.getPrefix == parent && n.getString!.startsWith "_proof_" then
        match env.find? n with
        | some (.thmInfo v) => some <| mkApp (mkConst `checkedProof)
            (expandNot (v.type.instantiateLevelParams v.levelParams us))
        | _ => none
      else none
    | _ => none

private def lifted := [`SSA.FMap.mapOn._proof_1, `SSA.SC.Pool.LzSt.instMulAction._proof_1,
  `SSA.SC.Pool.LzSt.instMulAction._proof_2]

-- The module compiler eta-expands these proof fields. Contract just
-- applications of the three named proofs, whose types we also export.
private def contractFields (e : Expr) : Expr :=
  e.replace fun a =>
    if a.isLambda && (a.eta.getAppFn.constName?.any fun n => lifted.contains (n.replacePrefix oldVer pool))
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
      | "derived", .defnInfo v => encode f v.value
      | "theorem", .thmInfo v =>
        if n == pool ++ `LzSt.smul_def then encode f v.value else pure Json.null
      | _, _ => throw <| IO.userError s!"Wrong kind for {n}"
    IO.println (toJson (n, publicName, kind, c.levelParams, params c.type, ← encode f c.type, data)).compress
  let aux := [`Env.lazyMulAction._aux_1, `Env.lazyMulAction._proof_3, `Env.lazyMulAction._proof_4,
    `Env.restMulAction._aux_1, `Env.restMulAction._proof_3, `Env.restMulAction._proof_4, `Lbl.ent.match_1]
  for n in lifted ++ aux.map (pool ++ ·) do
    let c ← get env (if orig then n else ren n)
    let value ← match c with
      | .defnInfo v => encode f v.value
      | .thmInfo _ => pure Json.null
      | _ => throw <| IO.userError s!"Bad auxiliary {n}"
    IO.println (toJson (n, c.levelParams, ← encode f c.type, value)).compress
  for k in [`LIx.casesOn, `RIx.casesOn, `LIx.toR._sparseCasesOn_1, `LIx.toR._sparseCasesOn_2,
      `LIx.toR._sparseCasesOn_3, `RIx.toL._sparseCasesOn_1, `RIx.toL._sparseCasesOn_2,
      `BackTbl.match_1, `LIx.fam.match_1, `LIx.toR.match_1, `RIx.fam.match_1,
      `RIx.toL.match_1, `instDecidableEqLIx.decEq, `instDecidableEqRIx.decEq, `lzOf.match_1,
      `instDecidableEqLIx.decEq.match_1, `instDecidableEqRIx.decEq.match_1] do
    let n := pool ++ k
    let .defnInfo v ← get env (if orig then n else ren n)
      | throw <| IO.userError s!"Wrong kind of auxiliary {n}"
    let value := if k.getString! == "decEq" then liftTypes env v.name v.value else v.value
    IO.println (toJson (k, v.levelParams, ← encode f v.type, ← encode f value)).compress

public def main (argv : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [mode, path] := argv | throw <| IO.userError "Expected source, port or reverse and a name table"
  let mut rows := #[]
  for line in (← IO.FS.lines path).toList.drop 1 do
    let [stem, n, m, kind] := line.splitOn "\t" | throw <| IO.userError line
    rows := rows.push (stem.toName, n.toName, m.toName, kind)
  unless rows.size == 330 do throw <| IO.userError "Incomplete inventory"
  let mods ← match mode with
    | "source" => pure #[source ++ `PoolLazyBackOk]
    | "port" => pure #[root ++ `Thms, inv ++ `Thms, thirteen ++ `Thms, older ++ `Thms, prior ++ `Thms, old ++ `Thms]
    | "reverse" => pure #[old ++ `Thms, prior ++ `Thms, older ++ `Thms, thirteen ++ `Thms, inv ++ `Thms, root ++ `Thms]
    | _ => throw <| IO.userError mode
  let imports := mods.map fun n => ({module := n} : Import)
  let env ← importModules imports {} (level := .private)
  unless mode == "source" do
    let mut history : NameMap Name := {}
    for line in (← IO.FS.lines "docs/ssa/ssa-v2/pool-lazy-inv-names.tsv").toList.drop 1 do
      let [stem, _, m, _] := line.splitOn "\t" | throw <| IO.userError line
      history := history.insert m.toName stem.toName
    owners history env (← importModules imports {} (level := .exported)) rows
  dump env (mode == "source") rows
