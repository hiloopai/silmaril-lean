module

public import Lean

/-!
Independent cross-toolchain and ownership check of Neel Krishnaswami's guarded
SC semantics. The expression encoding follows the SSA pool-rounds audit.
-/

open Lean

private def api := `Silmaril.SSA.KrishnaswamiStartedTotal
private def impl := `Silmaril.Proofs.SSA.KrishnaswamiStartedTotal

private structure Row where
  pin : String
  sourceModule : Name
  source : Name
  target : Name
  owner : Name

private def readRows (file : String) : IO (Array Row) := do
  let lines ← IO.FS.lines file
  let mut rows := #[]
  for line in lines.extract 1 lines.size do
    let [pin, path, src, dst, owner] := line.splitOn "\t"
      | throw <| IO.userError "Invalid declaration row"
    let moduleName := ((path.replace "lean/" "").replace ".lean" "").replace "/" "."
    rows := rows.push ⟨pin, moduleName.toName, src.toName, dst.toName, owner.toName⟩
  unless rows.size == 98 do throw <| IO.userError "Incomplete declaration map"
  return rows

private def lookup (env : Environment) (n : Name) : IO ConstantInfo := do
  let some v := env.find? n | throw <| IO.userError s!"Missing {n}"
  return v

private def owners (env : Environment) (rows : Array Row) : IO Nat := do
  let exports ← importModules #[{module := api ++ `Thms}] {} (level := .exported)
  let mut expected : Std.HashMap Name Name := {}
  for m in env.header.modules, data in env.header.moduleData do
    unless api.isPrefixOf m.module || impl.isPrefixOf m.module do continue
    unless m.importAll && m.hasData && data.isModule do
      throw <| IO.userError s!"Incomplete module {m.module}"
    for c in data.constants do
      -- Well-founded recursion realizes this reserved simplifier theorem.
      -- It must also pass the uniqueness check against every imported module.
      let congr := c.name == `SSA.Pool.HasStart.congr_simp && c.isTheorem &&
        m.module == api ++ `Thread.PoolTotBelow.Defs
      unless (`SSA.V5f8fd950).isPrefixOf c.name || (`SSA.V99f14096).isPrefixOf c.name ||
          (`SSA.StartedTotal).isPrefixOf c.name || isPrivateName c.name || congr do
        throw <| IO.userError s!"Generated a declaration outside this overlay: {c.name}"
      expected := expected.insert c.name m.module
  let mut seen : NameHashSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    for c in data.constants do
      let some owner := expected[c.name]? | continue
      unless !seen.contains c.name && owner == m.module &&
          env.getModuleIdxFor? c.name == env.getModuleIdx? owner do
        throw <| IO.userError s!"Duplicate or wrong owner for {c.name}"
      seen := seen.insert c.name
  unless seen.size == expected.size do throw <| IO.userError "Incomplete owner check"
  let mut names : NameHashSet := {}
  for r in rows do
    let n := r.target
    unless !names.contains n && exports.contains n && expected[n]? == some r.owner do
      throw <| IO.userError s!"Unexpected export or owner for {n}"
    names := names.insert n
    let h ← lookup env n
    if h.isTheorem then
      let p := n.getPrefix ++ Name.mkSimple ("proof_" ++ n.getString!)
      let b ← lookup env p
      let owner := r.owner.getPrefix.replacePrefix api impl
      unless !exports.contains p && expected[p]? == some owner && b.isTheorem && h.type == b.type &&
          (h.value? true).map Expr.eta == some (mkConst p (h.levelParams.map mkLevelParam)) do
        throw <| IO.userError s!"Incorrect proof forwarding for {n}"
  for n in [`stage_of_legacy, `stage_zero_iff, `of_legacy, `validAt_of_legacy, `validReg_of_legacy] do
    let dst := `SSA.StartedTotal ++ n
    unless exports.contains dst && expected[dst]? == some (api ++ `Compatibility.Thms) do
      throw <| IO.userError s!"Missing independent comparison {dst}"
  return seen.size

private instance : ToJson LMVarId := ⟨fun _ => .null⟩
deriving instance ToJson for Level, Literal, BinderInfo

private partial def encode (e : Expr) : IO Json := do
  let node (tag : String) (xs : Array Json) := Json.arr (#[toJson tag] ++ xs)
  match e with
  | .bvar i => return node "var" #[toJson i]
  | .const n us => return node "const" #[toJson n, toJson us]
  | .sort u => return node "sort" #[toJson u]
  | .proj n i a => return node "proj" #[toJson n, toJson i, ← encode a]
  | .app a b => return node "app" #[← encode a, ← encode b]
  | .lit l => return node "lit" #[toJson l]
  | .forallE _ a b k => return node "pi" #[toJson k, ← encode a, ← encode b]
  | .lam _ a b k => return node "lam" #[toJson k, ← encode a, ← encode b]
  | .letE _ a v b d => return node "let" #[toJson d, ← encode a, ← encode v, ← encode b]
  | .mdata _ x => encode x
  | _ => throw <| IO.userError "Open expression"

private def params : Expr → List Name
  | .forallE n _ b _ => n.eraseMacroScopes :: params b
  | _ => []

private def dump (c : ConstantInfo) (name : Name) : IO Unit := do
  let kind ← match c with
    | .inductInfo v => pure <| toJson ("inductive", v.numParams, v.numIndices, v.ctors)
    | .ctorInfo v => pure <| toJson ("ctor", v.induct, v.cidx, v.numParams, v.numFields)
    | .recInfo v => pure <| toJson ("rec", v.numParams, v.numIndices, v.numMotives, v.numMinors)
    | .defnInfo _ => pure (toJson "def")
    | .thmInfo _ => pure (toJson "thm")
    | _ => throw <| IO.userError s!"Unexpected kind at {name}"
  let value ← match c with
    | .defnInfo v => encode v.value
    | .recInfo v =>
      let rules ← v.rules.mapM fun r => do return toJson (r.ctor, r.nfields, ← encode r.rhs)
      pure (toJson rules)
    | _ => pure Json.null
  let row := #[toJson name, kind, toJson c.levelParams, toJson (params c.type), ← encode c.type, value]
  IO.println (toJson row).compress

private def emit (env : Environment) (rows : Array Row) (mode : String) : IO Unit := do
  for r in rows do
    let port := mode == "port"
    if !port && r.pin != mode then continue
    let name := if port then r.target else r.source
    if !port && env.getModuleIdxFor? name != env.getModuleIdx? r.sourceModule then
      throw <| IO.userError s!"Unexpected source module for {name}"
    dump (← lookup env name) r.target
    let generated :=
      if r.source == `SSA.SC.Pool.GoodCl then
        [`mk, `rec, `thr, `run, `free, `stopped, `out, `rest]
      else if r.source == `SSA.SC.Pool.TotClO then
        [`_unary, `eq_1, `eq_def]
      else if r.source == `SSA.Ref.scRunsTotClSafety || r.source == `SSA.Ref.scTotClSafety then
        [`match_1]
      else []
    for n in generated do dump (← lookup env (name ++ n)) (r.target ++ n)

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [mode, file] := args | throw <| IO.userError "Expected mode and name map"
  let rows ← readRows file
  let src := #[`SSA.SC.Thread.PoolLocalEnds, `SSA.SC.Conc.TotClSafety,
    `SSA.SC.Conc.TotClEnd, `SSA.SC.Conc.TotClRo]
  let port := mode == "owners" || mode == "port"
  unless port || mode == "5f8fd950" || mode == "99f14096" do
    throw <| IO.userError "Unknown revision"
  let modules := if port then #[api ++ `Thms] else src
  let env ← importModules (modules.map fun n => {module := n}) {} (level := .private)
  if port then
    let count ← owners env rows
    if mode == "owners" then
      IO.println s!"Verified {count} kernel owners and {rows.size} mapped exports."
      return
  emit env rows mode
