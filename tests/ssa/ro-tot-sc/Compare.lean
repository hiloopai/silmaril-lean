module

public import Lean

/-!
Compare Neel Krishnaswami's SC applications at both toolchains.
Expression encoding follows the guarded hereditary SC audit.
-/

open Lean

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

private def dump (env : Environment) (c : ConstantInfo) : IO Unit := do
  let value ← match c with
    | .defnInfo v => encode v.value
    | .thmInfo _ => pure Json.null
    | _ => throw <| IO.userError s!"Unexpected kind at {c.name}"
  let owner := env.header.moduleNames[(env.getModuleIdxFor? c.name).get!.toNat]!
  IO.println (toJson #[toJson c.name, toJson owner, toJson c.levelParams, toJson (params c.type),
    ← encode c.type, value]).compress

private def refs (xs : Array Name) : Json :=
  toJson (xs.filter (fun n => n.getRoot == `SSA || n.isInternal))

/-- Include generated declarations in the reachability graph. Only public
source declarations with a compiler range belong in the inventory. -/
private def graph (env : Environment) : IO Unit := do
  for m in env.header.modules, data in env.header.moduleData do
    unless (`SSA.SC).isPrefixOf m.module do continue
    let idx := (env.getModuleIdx? m.module).get!
    let mut locs : NameHashSet := {}
    for (n, _) in declRangeExt.getModuleEntries env idx .server do
      if !n.isInternal then locs := locs.insert n
    for c in data.constants do
      let val := ((c.value? true).map (·.getUsedConstants)).getD #[]
      IO.println (toJson #[toJson "edge", toJson c.name, toJson m.module,
        toJson (locs.contains c.name), toJson c.isTheorem, refs c.type.getUsedConstants, refs val]).compress

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [side, path] := args | throw <| IO.userError "Expected side and name list"
  let root := if side == "source" then `SSA.SC else `Silmaril.SSA.KrishnaswamiRoTot.SC.Thms
  let env ← importModules #[{module := root}] {} (level := .private)
  if side == "source" then graph env
  for key in ← IO.FS.lines path do
    let some c := env.find? key.toName | throw <| IO.userError s!"Missing {key}"
    dump env c
