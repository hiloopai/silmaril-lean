module

public import Lean

/-!
Compare Neel Krishnaswami's SC thread colours at e274cab7. Run without
arguments to check exports, unique owners and proof forwarding. The two
export modes read object files with their own toolchain.
-/

open Lean

private def src := `SSA.SC.Thread.PoolColours
private def root := `Silmaril.SSA.KrishnaswamiPoolColours
private def topic := root ++ `Thread.PoolColours
private def impl := `Silmaril.Proofs.SSA.KrishnaswamiPoolColours.Thread.PoolColours
private def ns := `SSA.SC.Pool

private def theorems := [
  `forall₂_of_mem, `forall₂_exists_left, `forall₂_exists_right, `forall₂_dropLast,
  `forall₂_pairwise, `mem_dropLast_or, `Step.eq_ret, `Step.pool_val_of_ne,
  `rsplit_step_data, `rsplit_move_data, `Rounds.of_tr, `Rounds.of_move,
  `Colours.no_ret, `Colours.mem_pool, `Colours.step, `Colours.move,
  `RoundAt.ret_cont, `Colours.snoc, `Colours.fin, `Colours.init]

private def decls : List Name :=
  [`Rd, `Colours, `Colours.mk, `Colours.rec, `Colours.last, `Colours.apart, `Colours.cover] ++ theorems

private def proofName (n : Name) :=
  ns ++ n.getPrefix ++ Name.mkSimple ("proof_" ++ n.getString!)

private def owners (env : Environment) : IO Unit := do
  let exports ← importModules #[{module := root ++ `Thms}] {} (level := .exported)
  let mut expected : Std.HashMap Name Name := {}
  for n in decls do
    let mod := if theorems.contains n then `Thms else `Defs
    expected := expected.insert (ns ++ n) (topic ++ mod)
    unless exports.contains (ns ++ n) && !env.contains (`SSA.Pool ++ n) do
      throw <| IO.userError s!"Missing or duplicated export {n}"
  for n in theorems do
    let p := proofName n
    expected := expected.insert p impl
    let some h := env.find? (ns ++ n) | throw <| IO.userError s!"Missing {n}"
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

-- Retain the new declarations and the records imported from PoolRounds.
private def rename (n : Name) : Name := Id.run do
  if n == `Union.union then return `Max.max
  if n == `Finset.instUnion then return `Finset.instMax
  if n == `SSA.SC.Pool.Cfg.sans then return `SSA.Pool.Cfg.sansD16
  for r in [`RStart, `RoundAt, `Rounds, `Rd, `Colours] ++ theorems do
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

private def dump (env : Environment) (source : Bool) : IO Unit := do
  let f := if source then rename else id
  for n in decls do
    let some c := env.find? (ns ++ n) | throw <| IO.userError s!"Missing {n}"
    if source && env.getModuleIdxFor? c.name != env.getModuleIdx? src then
      throw <| IO.userError s!"Wrong source owner of {n}"
    let kind ← match c with
      | .inductInfo v => pure <| toJson ("inductive", v.numParams, v.numIndices, v.ctors)
      | .ctorInfo v => pure <| toJson ("ctor", v.induct, v.cidx, v.numParams, v.numFields)
      | .recInfo v => pure <| toJson ("rec", v.numParams, v.numIndices, v.numMotives, v.numMinors)
      | .defnInfo _ => pure (toJson "def")
      | .thmInfo _ => pure (toJson "theorem")
      | _ => throw <| IO.userError s!"Unexpected kind at {n}"
    let value ← match c with
      | .defnInfo v => encode f v.value
      | .thmInfo v => if theorems.contains n then pure Json.null else encode f v.value
      | .recInfo v =>
        let rules ← v.rules.mapM fun r => do return toJson (r.ctor, r.nfields, ← encode f r.rhs)
        pure (toJson rules)
      | _ => pure Json.null
    let row := #[toJson c.name, kind, toJson c.levelParams, toJson (params c.type), ← encode f c.type, value]
    IO.println (toJson row).compress
  -- Check the values underlying the finite-set union spelling change.
  let fieldMap n := ((f n).replacePrefix `Union `Max).replacePrefix `Finset.instUnion `Finset.instMax
  for n in (if source then [`Finset.instUnion, `Union.union] else [`Finset.instMax, `Max.max]) do
    let some (.defnInfo v) := env.find? n | throw <| IO.userError s!"Missing definition {n}"
    IO.println (toJson #[toJson (f n), ← encode fieldMap v.type, ← encode fieldMap v.value]).compress
  for n in (if source then [`Union.mk, `Finset.instUnion._proof_1] else
      [`Max.mk, `Finset.instMax._proof_1]) do
    let some c := env.find? n | throw <| IO.userError s!"Missing {n}"
    IO.println (toJson #[toJson (fieldMap n), ← encode fieldMap c.type]).compress

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  match args with
  | ["source"] =>
    dump (← importModules #[{module := src}] {} (level := .private)) true
  | [] | ["port"] =>
    let env ← importModules #[{module := root ++ `Thms}] {} (level := .private)
    owners env
    if args.isEmpty then IO.println "Checked 27 public declarations and 20 proof forwarders."
    else dump env false
  | _ => throw <| IO.userError "Expected source, port or no arguments"
