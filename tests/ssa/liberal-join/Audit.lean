module

public import Lean

/-! Structural comparison of Neel Krishnaswami's live-run and SC modules at
6807f849, with a second source export at the intermediate dd41cec8. -/

open Lean

private def root := `Silmaril.SSA.KrishnaswamiLiberalJoin
private def ver := `SSA.V6807f849
private def prior := `Silmaril.SSA.KrishnaswamiLazyBackStart.Thms
private def pool := `SSA.SC.Pool

private def source (stem : Name) : Name :=
  (if stem == `SysLive then `SSA.Generic.Machine.Run else `SSA.SC.Thread) ++ stem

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

-- Two types use the pattern match first declared by rhs_lk_eq. Each
-- split module gets its own matcher. Check their definitional equality.
private def sameType (env : Environment) (c v : ConstantInfo) : Bool :=
  if c.type == v.type then true
  else [ver ++ `SC.Pool.rhs_lk_eq, ver ++ `SC.Pool.BackTbl.update].contains c.name &&
    Kernel.isDefEqGuarded env {} c.type v.type

private def owners (env exports : Environment) (table : Array (Name × Name × Name × String)) : IO Unit := do
  let earlier ← importModules #[{module := prior}] {} (level := .private)
  let mut expected : NameMap Name := {}
  for (stem, _, n, kind) in table do
    unless ver.isPrefixOf n do
      let some i := earlier.getModuleIdxFor? n | throw <| IO.userError s!"Missing earlier owner {n}"
      let a ← get env n
      let b ← get earlier n
      unless a.type == b.type && a.levelParams == b.levelParams && a.value? true == b.value? true do
        throw <| IO.userError s!"Changed earlier declaration {n}"
      expected := expected.insert n earlier.header.moduleNames[i]!
      continue
    let owner := root ++ (if stem == `SysLive then `Run else `Thread) ++ stem ++ (if kind == "theorem" then `Thms else `Defs)
    expected := expected.insert n owner
  let cmp := ver ++ `SC.Pool.Comparison.invariant_iff
  expected := expected.insert cmp (root ++ `Thms)
  let supported := ver ++ `SC.Pool.Comparison.invariant_iff_of_support
  expected := expected.insert supported (root ++ `Thms)
  for n in [`BackInv.park_sub, `BackInv.fix_own, `target_supports] do
    expected := expected.insert (`SSA.Vdd41cec8.SC.Pool ++ n) (root ++ `Thms)
  let mut forwards := 0
  for (n, m) in expected.toList do
    unless exports.contains n do throw <| IO.userError s!"Missing public name {n}"
    unless ver.isPrefixOf n && n != supported && m.getString! == "Thms" do continue
    let c ← get env n
    let p := proofOf n
    let v ← get env p
    unless c.isTheorem && v.isTheorem && !exports.contains p && c.levelParams == v.levelParams &&
        sameType env c v && (c.value? true).map Expr.eta == some (mkConst p (v.levelParams.map Level.param)) do
      throw <| IO.userError s!"Incorrect proof reference {n}"
    let impl := if n == cmp then root ++ `Comparison else m.getPrefix
    expected := expected.insert p (impl.replacePrefix `Silmaril.SSA `Silmaril.Proofs.SSA)
    forwards := forwards + 1
  unless forwards == 184 do throw <| IO.userError s!"Incomplete proof inventory ({forwards})"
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

-- The module compiler eta-expands the finite map's domain proof.
private def contract (f : Name → Name) (e : Expr) : Expr :=
  e.replace fun a =>
    if a.isLambda && (a.eta.getAppFn.constName?.any fun n =>
        f n == ver ++ `SC.Pool.FMap.pick._proof_1) then some a.eta else none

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
      | "def", .defnInfo v | "abbrev", .defnInfo v | "instance", .defnInfo v => encode f (contract f v.value)
      | "projection", .thmInfo v => encode f v.value
      | "theorem", .thmInfo _ => pure Json.null
      | _, _ => throw <| IO.userError s!"Wrong kind for {n}"
    IO.println (toJson (n, publicName, kind, c.levelParams, params c.type, ← encode f c.type, data)).compress

  for k in [`FMap.pick._proof_1, `LIx.toR.match_1, `RIx.toL.match_1,
      `LIx.toR._sparseCasesOn_1, `LIx.toR._sparseCasesOn_2, `LIx.toR._sparseCasesOn_3,
      `RIx.toL._sparseCasesOn_1, `RIx.toL._sparseCasesOn_2, `rhs_lk_eq.match_1,
      `Lbl.gv.match_1, `Lbl.isLk.match_1, `Lbl.takes.match_1, `Lbl.gv._sparseCasesOn_1,
      `Lbl.isLk._sparseCasesOn_1, `Lbl.takes._sparseCasesOn_1] do
    let n := pool ++ k
    let c ← get env (if orig then n else ren n)
    let value ← match c with
      | .defnInfo v => encode f v.value
      | .thmInfo _ => pure Json.null
      | _ => throw <| IO.userError s!"Bad auxiliary {k}"
    IO.println (toJson (n, c.levelParams, ← encode f c.type, value)).compress

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [mode, path, ok, start] := args | throw <| IO.userError "Expected mode and three name tables"
  let mut history : NameMap Name := {}
  for earlier in [ok, start] do
    for line in (← IO.FS.lines earlier).toList.drop 1 do
      let [_, n, p, _] := line.splitOn "\t" | throw <| IO.userError line
      history := history.insert n.toName p.toName
  let mut rows := #[]
  for line in (← IO.FS.lines path).toList.drop 1 do
    let [stem, n, p, k] := line.splitOn "\t" | throw <| IO.userError line
    rows := rows.push (stem.toName, n.toName, p.toName, k)
  unless rows.size == (if mode.startsWith "mid" then 289 else 367) && history.toList.length == 396 do
    throw <| IO.userError "Incomplete name tables"
  let mods ← match mode with
    | "source" => pure #[source `PoolLazyPreStart, source `PoolLiberalJoinOk, source `SysLive]
    | "mid" => pure #[source `PoolLazyPreStart, source `PoolLiberalJoin]
    | "port" | "mid-port" => pure #[root ++ `Thms, prior]
    | "reverse" | "mid-reverse" => pure #[prior, root ++ `Thms]
    | _ => throw <| IO.userError mode
  let imports := mods.map fun n => ({module := n} : Import)
  let env ← importModules imports {} (level := .private)
  let orig := mode == "source" || mode == "mid"
  unless orig do
    let exports ← importModules imports {} (level := .exported)
    if mode.startsWith "mid" then
      for (_, _, n, _) in rows do
        unless exports.contains n do throw <| IO.userError s!"Missing intermediate public name {n}"
    else
      owners env exports rows
  dump env history orig rows
