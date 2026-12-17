module

import Lean

/-! Emit Neel Krishnaswami's declarations from either compiler for offline comparison.
This is an executable test. The library imports none of this code. -/

open Lean

private structure Row where
  stem : Name
  src : Name
  dst : Name

private def rows (path : String) : IO (Array Row) := do
  let mut result := #[]
  for line in (← IO.FS.lines path).toList.drop 1 do
    let row ← match line.splitOn "\t" with
      | [m, n, d, _] | [m, n, _, _, d, _, _] => pure (Row.mk m.toName n.toName d.toName)
      | _ => throw <| IO.userError line
    result := result.push row
  return result

private def original (name : Name) : Name := Id.run do
  let n := (privateToUserName? name).getD name
  if (`SSA.Pool).isPrefixOf n then return n.replacePrefix `SSA.Pool `SSA.SC.Pool
  let top := n.components.take 2 |>.foldl (· ++ ·) .anonymous
  if (`SSA).isPrefixOf top && top.getString!.startsWith "V" && top.getString!.length == 9 then
    return n.replacePrefix top `SSA
  return n

-- Keep binder annotations and universe arguments. Ignore elaborator metadata
-- and macro scope numbers. Constants and projection owners use source spelling.
private def expr : Expr → String
  | .mdata _ b => expr b
  | .proj n i e => s!"(proj {original n} {i} {expr e})"
  | .const n us => s!"(c {original n} {us})"
  | .app f a => s!"(app {expr f} {expr a})"
  | .lam n t b i => s!"(lam {n.eraseMacroScopes} {reprStr i} {expr t} {expr b})"
  | .forallE n t b i => s!"(pi {n.eraseMacroScopes} {reprStr i} {expr t} {expr b})"
  | .letE n t v b d => s!"(let {n.eraseMacroScopes} {d} {expr t} {expr v} {expr b})"
  | e => reprStr e

-- On a parameterized one-constructor Prop with no indices, Lean 4.34
-- generates recOn/casesOn using the recursor, with an eta expansion of
-- the minor premise in casesOn. The nightly applies the minor premise
-- to the projections and aliases recOn to casesOn. Check those exact
-- shapes before converting the former pair to the latter.
private def lambdas (ty : Expr) (n : Nat) (body : Expr) : IO Expr := do
  match n, ty with
  | 0, _ => return body
  | k+1, .forallE x t b info => return .lam x t (← lambdas b k body) info
  | _, _ => throw <| IO.userError "Short eliminator telescope"

private def value (env : Environment) (d : DefinitionVal) : IO Expr := do
  let parent := d.name.getPrefix
  let label := d.name.getString!
  unless ["casesOn", "recOn"].contains label &&
      [`SSA.SC.Pool.FwdAt, `SSA.SC.Pool.OLOk, `SSA.SC.Pool.S4At].contains (original parent) do
    return d.value
  let some (.inductInfo ind) := env.find? parent | throw <| IO.userError "Missing structure"
  let [ctor] := ind.ctors | throw <| IO.userError "Expected one constructor"
  let some (.ctorInfo mk) := env.find? ctor | throw <| IO.userError "Missing constructor"
  unless ind.numIndices == 0 && !ind.isRec do throw <| IO.userError "Unexpected structure shape"
  let levels := d.levelParams.map mkLevelParam
  let n := ind.numParams + 3
  let fields := (Array.range mk.numFields).map fun i => Expr.proj parent i (.bvar 1)
  let modern ← if label == "recOn" then pure (mkConst (parent ++ `casesOn) levels)
    else lambdas d.type n (mkAppN (.bvar 0) fields)
  if modern == d.value then return d.value
  let args := ((Array.range (n-2)).map fun i => mkBVar (n-1-i)) ++ #[mkBVar 0, mkBVar 1]
  let expected ← lambdas d.type n (mkAppN (mkConst (parent ++ `rec) levels) args)
  let actual := d.value.replace fun e => match e with
    | .app fn arg =>
      if fn.isAppOf (parent ++ `rec) && fn.getAppNumArgs == n-2 then
        some (.app fn arg.eta)
      else none
    | _ => none
  unless expected == actual do throw <| IO.userError s!"Unexpected eliminator {d.name}"
  return modern

private def record (env : Environment) (c : ConstantInfo) : IO String := do
  let layout ← match c with
    | .defnInfo d => pure s!"def {reprStr d.safety} {expr (← value env d)}"
    | .thmInfo _ => pure "theorem"
    | .inductInfo d =>
      pure s!"ind {d.numParams} {d.numIndices} {d.ctors.map original} {d.all.map original}"
    | .ctorInfo d => pure s!"ctor {original d.induct} {d.cidx} {d.numParams} {d.numFields}"
    | .recInfo d =>
      let rules := d.rules.map fun r => s!"{original r.ctor} {r.nfields} {expr r.rhs}"
      pure s!"rec {d.all.map original} {d.numParams} {d.numIndices} {d.numMotives} {d.numMinors} {d.k} {rules}"
    | _ => throw <| IO.userError s!"Unexpected declaration {c.name}"
  return s!"{original c.name}\t{c.levelParams}\t{expr c.type}\t{layout}"

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let order :: tables := args | throw <| IO.userError "Expected source or order and tables"
  let mut entries := #[]
  let mut mapping : NameMap Name := {}
  for path in tables do
    for r in ← rows path do
      if let some n := mapping.find? r.src then
        unless n == r.dst do throw <| IO.userError s!"Inconsistent mapping {r.src}"
      else
        mapping := mapping.insert r.src r.dst
        entries := entries.push r
  if entries.isEmpty then throw <| IO.userError "Empty snapshot"
  let source := order == "source"
  let modules := if source then (entries.toList.map fun r => `SSA.SC.Thread ++ r.stem).eraseDups
    else [order.toName]
  let env ← importModules (modules.toArray.map fun m => ({ module := m } : Import)) {}
    (level := .private)
  for r in entries do
    let name := if source then r.src else r.dst
    let some c := env.find? name | throw <| IO.userError s!"Missing {name}"
    unless original name == r.src do throw <| IO.userError s!"Wrong spelling {name}"
    if source then
      let some i := env.getModuleIdxFor? name | throw <| IO.userError s!"No module for {name}"
      unless env.header.moduleNames[i.toNat]! == `SSA.SC.Thread ++ r.stem do
        throw <| IO.userError s!"Wrong source owner {name}"
    else
      let mut used := c.type.getUsedConstants
      if let .defnInfo d := c then used := used ++ d.value.getUsedConstants
      for n in used do
        if let some dst := mapping.find? (original n) then
          unless dst == n do throw <| IO.userError s!"Wrong edition of {n} in {name}"
    IO.println (← record env c)
