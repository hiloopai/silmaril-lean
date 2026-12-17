module

public import Lean

/-!
Compare Neel Krishnaswami's two SC pool modules at c93ed2c8. Both
toolchains read their own objects. The expression format and finite-set
union comparison follow PoolColoursAudit.lean.
-/

open Lean

private def root := `Silmaril.SSA.KrishnaswamiPoolLiberal
private def ns := `SSA.SC.Pool
private def src (topic : Name) := `SSA.SC.Thread ++ topic

private def adv := [`Colours.Adv, `Colours.Adv.refl, `Colours.Adv.snoc, `Colours.Adv.fin, `Colours.Adv.rec]
private def advProofs := [`Colours.Adv.starts, `mem_getLast?_concat, `Colours.ready_silent,
  `Colours.ready, `Colours.step_adv]

private def lib := [`stripTok, `LibSt, `LibSt.mk, `LibSt.rec, `LibSt.pool, `LibSt.prod, `LibSt.env,
  `LibSt.free, `LibSt.priv, `LibSt.instSMulFinPermOfMulActionOfArgOfRetOfNominal,
  `LibSt.start, `LibSt.smul_def,
  `FinPerm.map_one_lib, `FinPerm.map_mul_lib, `LibSt.instMulAction,
  `LbThr, `LbThr.out, `LbThr.own, `LbThr.rec, `Env.liberal, `Env.liberalMulAction]
private def libProofs := [`LibSt.supports_iff, `FMap.smul_without, `FMap.without_empty,
  `stripTok_smul, `stripTok_empty, `new_smul, `LbThr.smul, `LbThr.known, `LbThr.made_eq,
  `LbThr.made, `Env.Named.liberal, `liberal_part_start, `liberal_start, `Start.liberal]

private def topics := [
  (`PoolColoursAdv, adv.map (ns ++ ·), advProofs.map (ns ++ ·)),
  (`PoolLiberal, `SSA.FMap.without :: lib.map (ns ++ ·), libProofs.map (ns ++ ·))]

private def proofName (n : Name) :=
  n.getPrefix ++ Name.mkSimple ("proof_" ++ n.getString!)

private def owners (env : Environment) : IO Unit := do
  let exports ← importModules #[{module := root ++ `Thms}] {} (level := .exported)
  let mut expected : Std.HashMap Name Name := {}
  for (topic, defs, proofs) in topics do
    let header := root ++ `Thread ++ topic
    for n in defs ++ proofs do
      expected := expected.insert n (header ++ if proofs.contains n then `Thms else `Defs)
      unless exports.contains n && !(ns.isPrefixOf n && env.contains (n.replacePrefix ns `SSA.Pool)) do
        throw <| IO.userError s!"Missing or duplicated export {n}"
    for n in proofs do
      let p := proofName n
      expected := expected.insert p (`Silmaril.Proofs.SSA.KrishnaswamiPoolLiberal.Thread ++ topic)
      let some h := env.find? n | throw <| IO.userError s!"Missing {n}"
      let some b := env.find? p | throw <| IO.userError s!"Missing {p}"
      unless !exports.contains p && h.isTheorem && b.isTheorem && h.type == b.type &&
          (h.value? true).map Expr.eta == some (mkConst p (h.levelParams.map mkLevelParam)) do
        throw <| IO.userError s!"Incorrect proof split at {n}"
  let mut seen : NameHashSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    for c in data.constants do
      if let some owner := expected[c.name]? then
        unless m.module == owner && !seen.contains c.name do
          throw <| IO.userError s!"Wrong or duplicate owner of {c.name}"
        seen := seen.insert c.name
  unless seen.size == expected.size do throw <| IO.userError "Incomplete ownership check"

private def rename (n : Name) : Name := Id.run do
  if n == `Union.union then return `Max.max
  if n == `Finset.instUnion then return `Finset.instMax
  if n == `Inter.inter then return `Min.min
  if n == `Finset.instInter then return `Finset.instMin
  if n == `SSA.SC.Pool.Cfg.sans then return `SSA.Pool.Cfg.sansD16
  if !ns.isPrefixOf n then return n
  for r in [`RStart, `RoundAt, `Rounds, `Rd, `Colours] ++ lib ++ libProofs ++ advProofs do
    if (ns ++ r).isPrefixOf n then return n
  return n.replacePrefix ns `SSA.Pool

-- Serialize expression constructors, including explicitness and universe
-- levels. An open expression is an error. Ignore only elaborator metadata
-- and local binder names inside expressions.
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

private def lifted := [`SSA.FMap.without._proof_1, `SSA.SC.Pool.LibSt.instMulAction._proof_1,
  `SSA.SC.Pool.LibSt.instMulAction._proof_2]

-- The module compiler eta-expands these proof fields. Contract just
-- applications of the three named proofs, whose types we also export.
private def contractFields (e : Expr) : Expr :=
  e.replace fun a =>
    if a.isLambda && (a.eta.getAppFn.constName?.any lifted.contains) then some a.eta else none

private def dump (env : Environment) (source : Bool) : IO Unit := do
  let f := if source then rename else id
  for (topic, defs, proofs) in topics do
    for n in defs ++ proofs do
      let some c := env.find? n | throw <| IO.userError s!"Missing {n}"
      if source && env.getModuleIdxFor? c.name != env.getModuleIdx? (src topic) then
        throw <| IO.userError s!"Wrong source owner of {n}"
      let kind ← match c with
        | .inductInfo v => pure <| toJson ("inductive", v.numParams, v.numIndices, v.ctors)
        | .ctorInfo v => pure <| toJson ("ctor", v.induct, v.cidx, v.numParams, v.numFields)
        | .recInfo v => pure <| toJson ("rec", v.numParams, v.numIndices, v.numMotives, v.numMinors)
        | .defnInfo _ => pure (toJson "def")
        | .thmInfo _ => pure (toJson "theorem")
        | _ => throw <| IO.userError s!"Unexpected kind at {n}"
      let value ← match c with
        | .defnInfo v => encode f (contractFields v.value)
        | .thmInfo v => if proofs.contains n then pure Json.null else encode f v.value
        | .recInfo v =>
          let rules ← v.rules.mapM fun r => do return toJson (r.ctor, r.nfields, ← encode f r.rhs)
          pure (toJson rules)
        | _ => pure Json.null
      let row := #[toJson c.name, kind, toJson c.levelParams, toJson (params c.type), ← encode f c.type, value]
      IO.println (toJson row).compress
  -- Proofs lifted out of the finite map and action definitions by Lean.
  for n in lifted do
    let some (.thmInfo v) := env.find? n | throw <| IO.userError s!"Missing proof {n}"
    IO.println (toJson #[toJson n, toJson v.levelParams, ← encode f v.type]).compress
  -- Compare the implementations behind the two spellings of ∪ and ∩.
  let fieldMap n :=
    let u := ((f n).replacePrefix `Union `Max).replacePrefix `Finset.instUnion `Finset.instMax
    (u.replacePrefix `Inter `Min).replacePrefix `Finset.instInter `Finset.instMin
  for srcName in [`Finset.instUnion, `Union.union, `Finset.instInter, `Inter.inter] do
    let n := if source then srcName else rename srcName
    let some (.defnInfo v) := env.find? n | throw <| IO.userError s!"Missing definition {n}"
    IO.println (toJson #[toJson (f n), ← encode fieldMap v.type, ← encode fieldMap v.value]).compress
  for srcName in [`Union.mk, `Finset.instUnion._proof_1, `Inter.mk, `Finset.instInter._proof_1] do
    let n := if source then srcName else fieldMap srcName
    let some c := env.find? n | throw <| IO.userError s!"Missing {n}"
    IO.println (toJson #[toJson (fieldMap n), ← encode fieldMap c.type]).compress

private def clientAxioms : CoreM Unit := do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut used : NameSet := {}
  let mut count := 0
  for topic in [`PoolColours, `PoolColoursAdv, `PoolLiberal, `PoolLiberalControls] do
    let mod := `tests.ssa.krishnaswami ++ topic
    let some idx := env.getModuleIdx? mod | throwError "Missing {mod}"
    let data := env.header.moduleData[idx.toNat]!
    unless env.header.modules[idx.toNat]!.importAll && !data.constants.isEmpty do
      throwError "Missing client bodies for {mod}"
    for c in data.constants do
      count := count + 1
      for ax in (← collectAxioms c.name) do
        unless allowed.contains ax do throwError "{c.name} depends on {ax}"
        used := used.insert ax
  IO.println s!"Checked {count} client constants. Transitive axioms are {used.toList}."

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  match args with
  | ["clients"] =>
    let env ← importModules #[{module := `tests.ssa.krishnaswami.PoolLiberalControls}] {} (level := .private)
    discard <| clientAxioms.toIO { fileName := "", fileMap := default } { env }
  | ["source"] =>
    dump (← importModules #[{module := src `PoolColoursAdv}, {module := src `PoolLiberal}] {} (level := .private)) true
  | [] | ["port"] =>
    let env ← importModules #[{module := root ++ `Thms}] {} (level := .private)
    owners env
    if args.isEmpty then IO.println "Checked 46 public declarations and 19 proof forwarders."
    else dump env false
  | _ => throw <| IO.userError "Expected source, port, clients or no arguments"
