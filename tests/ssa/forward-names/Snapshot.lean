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

-- Lean 4.34 and the Silmaril nightly use different instances for the same
-- operation. Recheck the native operator against this common implementation
-- at arbitrary α, DecidableEq α and operands. The foreign instance need
-- not exist in the current environment.
private def spelling (legacy : Bool) : Name × Name :=
  if legacy then (`Union.union, `Finset.instUnion) else (`Max.max, `Finset.instMax)

private def applyUnion (legacy : Bool) (u : Level) (α dec x y : Expr) : Expr :=
  let (op, inst) := spelling legacy
  mkApp4 (mkConst op [u]) (mkApp (mkConst `Finset [u]) α)
    (mkApp2 (mkConst inst [u]) α dec) x y

private def checkUnion (env : Environment) (legacy : Bool) : IO Unit := do
  let u := mkLevelParam `u
  let α := mkBVar 3
  let dec := mkBVar 2
  let x := mkBVar 1
  let y := mkBVar 0
  let sets := fun a => mkApp (mkConst `Finset [u]) a
  let close := fun body =>
    mkLambda `α .default (mkSort (.succ u)) <|
    mkLambda `dec .default (mkApp (mkConst `DecidableEq [.succ u]) (mkBVar 0)) <|
    mkLambda `x .default (sets (mkBVar 1)) <|
    mkLambda `y .default (sets (mkBVar 2)) body
  let val := fun s => mkApp2 (mkConst `Finset.val [u]) α s
  let union := mkApp4 (mkConst `Multiset.ndunion [u]) α dec (val x) (val y)
  let nodup := mkApp5 (mkConst `Multiset.Nodup.ndunion [u]) α dec (val x) (val y)
    (mkApp2 (mkConst `Finset.nodup [u]) α y)
  let ref := close (mkApp3 (mkConst `Finset.mk [u]) α union nodup)
  let observed := close (applyUnion legacy u α dec x y)
  let .ok rt := Kernel.check env {} ref | throw <| IO.userError "Invalid Finset.ndunion reference"
  let .ok ot := Kernel.check env {} observed | throw <| IO.userError "Invalid Finset operator"
  unless Kernel.isDefEqGuarded env {} rt ot && Kernel.isDefEqGuarded env {} ref observed do
    throw <| IO.userError "Finset operation differs from Multiset.ndunion"

private abbrev Scan := StateT Nat (Except String)

-- Only the saturated shape found at these pins is eligible. The decision
-- procedure is the binder immediately after the element type. Retain both
-- operands, including inner unions. Never rename a constant in isolation.
private def paired (legacy : Bool) (e : Expr) : Scan Expr := do
  match e with
  | .app f y =>
    match f with
    | .app (.app (.app (.const op [u]) (.app (.const fs [v]) (.bvar i)))
        (.app (.app (.const inst [w]) (.bvar j)) (.bvar k))) x =>
      if (op, inst) == spelling legacy && fs == `Finset &&
          u == mkLevelParam `u && u == v && v == w && i == j && i == k+1 then
        modify (· + 1)
        return applyUnion (!legacy) u (.bvar i) (.bvar k) (← paired legacy x) (← paired legacy y)
    | _ => pure ()
    if f.isAppOf (spelling legacy).1 && f.getAppNumArgs ≥ 4 then
      throw "Overapplied Finset operator"
    return .app (← paired legacy f) (← paired legacy y)
  | .const n _ =>
    if let .str _ leaf := n then
      if ["union", "instUnion", "max", "instMax", "inter", "instInter",
          "min", "instMin"].contains leaf then
        throw s!"Unexpected operator or instance {n}"
    return e
  | .forallE n t b i => return .forallE n (← paired legacy t) (← paired legacy b) i
  | .lam n t b i => return .lam n (← paired legacy t) (← paired legacy b) i
  | .letE n t a b d => return .letE n (← paired legacy t) (← paired legacy a) (← paired legacy b) d
  | .proj n i a => return .proj n i (← paired legacy a)
  | .mdata d a => return .mdata d (← paired legacy a)
  | _ => return e

private def controls : IO Unit := do
  let u := mkLevelParam `u
  let α := mkBVar 3
  let dec := mkBVar 2
  let x := mkBVar 1
  let y := mkBVar 0
  for legacy in [true, false] do
    let op := applyUnion legacy u α dec
    let alt := applyUnion (!legacy) u α dec
    let ok := op (op x y) x
    let .ok (translated, 2) := (paired legacy ok).run 0
      | throw <| IO.userError "Nested Finset control failed"
    unless translated == alt (alt x y) x do throw <| IO.userError "Changed operands"
    let (fn, inst) := spelling legacy
    let change := fun n m => ok.replace fun e =>
      if e.isConstOf n then some (mkConst m [u]) else none
    let lookalike := ok.replace fun e => match e with
      | .const n us => if n == fn || n == inst then some (mkConst (`Other ++ n) us) else none
      | _ => none
    let badInst := fun v a => mkApp4 (mkConst fn [u]) (mkApp (mkConst `Finset [u]) α)
      (mkApp2 (mkConst inst [v]) a dec) x y
    for bad in [change `Finset `Set, change `Finset `Other.Finset,
        change fn (`Other ++ fn), change inst (`Other ++ inst), lookalike,
        change fn `Inter.inter, change inst `Finset.instInter,
        badInst Level.zero α, badInst u x, applyUnion legacy u α y x y, alt x y,
        mkConst fn [u], mkConst inst [u], ok.appFn!, mkApp ok y] do
      if let .ok _ := (paired legacy bad).run 0 then
        throw <| IO.userError s!"Accepted malformed application {bad}"

private def checkCounts (pin : String) (rows touched applications : Nat) : IO Unit := do
  let expected ← match pin with
    | "f0941925" => pure (38, 23, 82)
    | "086d6bf5" => pure (290, 71, 344)
    | "96c4f21a" => pure (301, 72, 351)
    | _ => throw <| IO.userError s!"Unknown pin {pin}"
  unless (rows, touched, applications) == expected do
    throw <| IO.userError s!"Wrong Finset counts at {pin}: {rows}/{touched}/{applications}"

private def render (env : Environment) (legacy : Bool) (count : IO.Ref Nat) (e : Expr) : IO String := do
  match (paired legacy e).run 0 with
  | .error reason => throw <| IO.userError reason
  | .ok (other, hits) =>
    if hits != 0 then
      let .ok _ := Kernel.check env {} e | throw <| IO.userError "Ill-typed Finset context"
      count.modify (· + hits)
    return expr other

private def record (env : Environment) (display : Expr → IO String) (c : ConstantInfo) : IO String := do
  let layout ← match c with
    | .defnInfo d => pure s!"def {reprStr d.safety} {← display (← value env d)}"
    | .thmInfo _ => pure "theorem"
    | .inductInfo d =>
      pure s!"ind {d.numParams} {d.numIndices} {d.ctors.map original} {d.all.map original}"
    | .ctorInfo d => pure s!"ctor {original d.induct} {d.cidx} {d.numParams} {d.numFields}"
    | .recInfo d =>
      let rules ← d.rules.mapM fun r => do pure s!"{original r.ctor} {r.nfields} {← display r.rhs}"
      pure s!"rec {d.all.map original} {d.numParams} {d.numIndices} {d.numMotives} {d.numMinors} {d.k} {rules}"
    | _ => throw <| IO.userError s!"Unexpected declaration {c.name}"
  return s!"{original c.name}\t{c.levelParams}\t{← display c.type}\t{layout}"

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  controls
  let (output, args) := match args with
    | "--paired" :: file :: rest => (some file, rest)
    | _ => (none, args)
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
  let legacy := Lean.versionString == "4.34.0"
  checkUnion env legacy
  let some pin := (System.FilePath.mk tables.head!).fileStem | throw <| IO.userError "Missing pin"
  let count ← IO.mkRef 0
  let mut touched := 0
  let mut other := #[]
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
    let before ← count.get
    let line ← record env (render env legacy count) c
    if (← count.get) != before then touched := touched + 1
    if output.isSome then other := other.push line
    IO.println (← record env (fun e => pure (expr e)) c)
  checkCounts pin entries.size touched (← count.get)
  if let some file := output then
    IO.FS.writeFile file (String.intercalate "\n" other.toList ++ "\n")
