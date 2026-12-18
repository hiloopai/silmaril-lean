module

import Lean

/-! The two snapshot drivers include this test code in scratch.
Inspect native expressions before translating whole applications.
No declaration name map may rename an operator or instance. -/

namespace SplitPair
open Lean

private abbrev Walk := StateT Nat (Except String)

-- The affected S3 records have only Finset union. Older SSA files
-- also have intersections and Set operations, with other universes.
private def op (legacy union : Bool) : Name :=
  if legacy then (if union then `Union.union else `Inter.inter)
  else (if union then `Max.max else `Min.min)

private def inst (legacy union : Bool) (carrier : Name) : Name :=
  carrier ++ (if legacy then (if union then `instUnion else `instInter)
              else (if union then `instMax else `instMin))

private def reserved (n : Name) : Bool :=
  match n with
  | .str _ k => ["union", "inter", "min", "max", "instUnion", "instInter", "instMin", "instMax"].contains k
  | _ => false

-- These unrelated constants occur in the historical inventory. Keep them literally.
private def unchanged (n : Name) : Bool :=
  [`SSA.FMap.union, `SSA.Heap.union, `SSA.Machine.Sched.inter, `SSA.RA.Store.union,
   `Set.Finite.union].contains n

private def adjacent (u : Level) (a d : Expr) : Bool :=
  match a, d with
  | .bvar i, .bvar j => u == .param `u && i == j + 1
  | _, _ => false

private def walk (legacy history : Bool) (e : Expr) : Walk Expr := do
  match e with
  | .app f y =>
    -- In both historical editions there are also maxima of Nat and
    -- SSA.RA.View. Check their full applications and keep the spelling.
    if history then
      match f with
      | .app (.app (.app (.const `Max.max [.zero]) ty) proc) x =>
        match ty, proc with
        | .const `Nat [], .const `Nat.instMax [] =>
          modify (· + 1)
          return mkApp4 (mkConst `Max.max [.zero]) ty proc (← walk legacy history x) (← walk legacy history y)
        | .app (.const `SSA.RA.View []) a, .app (.app (.const `SSA.RA.View.instMax []) b) d =>
          unless a == b do throw "Different view elements"
          let a' ← walk legacy history a
          let d' ← walk legacy history d
          modify (· + 1)
          return mkApp4 (mkConst `Max.max [.zero]) (mkApp (mkConst `SSA.RA.View) a')
            (mkApp2 (mkConst `SSA.RA.View.instMax) a' d') (← walk legacy history x) (← walk legacy history y)
        | _, _ => pure ()
      | _ => pure ()
    match f with
    | .app (.app (.app (.const n [u]) (.app (.const ty [v]) a)) proc) x =>
      let union := n == op legacy true
      if union || (history && n == op legacy false) then
        unless v == u do throw "Different carrier universe"
        let expected := inst legacy union ty
        let other := mkConst (inst (!legacy) union ty) [u]
        let a' ← walk legacy history a
        let proc' ← match proc with
          | .app (.app (.const k [w]) b) d => do
            unless ty == `Finset && k == expected && w == u && b == a &&
                (history || adjacent u a d) do throw "Unexpected Finset instance, element or decision"
            pure (mkApp2 other a' (← walk legacy history d))
          | .app (.const k [w]) b => do
            unless history && ty == `Set && k == expected && w == u && b == a do
              throw "Unexpected Set instance or element"
            pure (mkApp other a')
          | _ => throw "Unexpected operator instance"
        modify (· + 1)
        return mkApp4 (mkConst (op (!legacy) union) [u]) (mkApp (mkConst ty [u]) a') proc'
          (← walk legacy history x) (← walk legacy history y)
    | _ => pure ()
    if f.getAppNumArgs ≥ 4 &&
        (f.isAppOf (op legacy true) || f.isAppOf (op legacy false) || (history && f.isAppOf `Max.max)) then
      throw "Overapplied operator"
    return .app (← walk legacy history f) (← walk legacy history y)
  | .const n _ =>
    if reserved n && !(history && unchanged n) then throw s!"Unpaired operator or instance {n}"
    return e
  | .lam n t b i => return .lam n (← walk legacy history t) (← walk legacy history b) i
  | .forallE n t b i => return .forallE n (← walk legacy history t) (← walk legacy history b) i
  | .letE n t a b d =>
    return .letE n (← walk legacy history t) (← walk legacy history a) (← walk legacy history b) d
  | .proj n i a => return .proj n i (← walk legacy history a)
  | .mdata d a => return .mdata d (← walk legacy history a)
  | _ => return e

-- Checking the surrounding closed term also checks both operands and
-- that the decision binder really has type DecidableEq for that element.
def checked (env : Environment) (legacy history : Bool) (e : Expr) : Except String (Expr × Nat) := do
  let (other, hits) ← (walk legacy history e).run 0
  if hits != 0 then
    let .ok _ := Kernel.check env {} e | throw "Ill-typed native operator context"
  return (other, hits)

-- Called on the original DAG during cumulative verification, before
-- comparing to public types and values. It has already been checked
-- in the source environment. No step rewrites a bare constant.
def fromHistory (e : Expr) : IO Expr := do
  return (← IO.ofExcept ((walk true true e).run 0)).1

def controls (env : Environment) (legacy : Bool) : IO Unit := do
  let u := Level.param `u
  let a := mkBVar 3
  let d := mkBVar 2
  let x := mkBVar 1
  let y := mkBVar 0
  let fs := fun a => mkApp (mkConst `Finset [u]) a
  let close := fun e =>
    mkLambda `a .default (mkSort (.succ u)) <|
    mkLambda `d .default (mkApp (mkConst `DecidableEq [.succ u]) (mkBVar 0)) <|
    mkLambda `x .default (fs (mkBVar 1)) <| mkLambda `y .default (fs (mkBVar 2)) e
  let build := fun side p q => mkApp4 (mkConst (op side true) [u]) (fs a)
    (mkApp2 (mkConst (inst side true `Finset) [u]) a d) p q
  let nested := fun side => close (build side y (build side x y))
  unless (checked env legacy false (nested legacy)).toOption == some (nested (!legacy), 2) do
    throw <| IO.userError "Typed nested unions changed operands"
  let fn := op legacy true
  let cls := inst legacy true `Finset
  let good := build legacy x y
  let swap := fun n k => good.replace fun h => if h.isConstOf n then some (mkConst k [u]) else none
  let withProc := fun level el dec =>
    mkApp4 (mkConst fn [u]) (fs a) (mkApp2 (mkConst cls [level]) el dec) x y
  let wrongPair := mkApp4 (mkConst (`Other ++ fn) [u]) (fs a)
    (mkApp2 (mkConst (`Other ++ cls) [u]) a d) x y
  let wrongCarrierLevel := good.replace fun e =>
    if e.isConstOf `Finset then some (mkConst `Finset [.zero]) else none
  for bad in [wrongCarrierLevel, mkConst fn [u], mkConst cls [u], good.appFn!, mkApp good y,
      swap `Finset `Set, swap `Finset `Other.Finset, swap fn (`Other ++ fn),
      swap cls (`Other ++ cls), wrongPair, swap fn (op legacy false),
      swap cls (inst legacy false `Finset), build (!legacy) x y,
      withProc .zero a d, withProc u x d, withProc u a y] do
    if let .ok _ := (walk legacy false bad).run 0 then
      throw <| IO.userError s!"Accepted malformed union {bad}"
  -- This application has the right shape, but the second operand is a decision procedure.
  let bad := close (build legacy x d)
  let .ok (_, 1) := (walk legacy false bad).run 0 | throw <| IO.userError "Bad type control"
  unless (checked env legacy false bad).toOption.isNone do throw <| IO.userError "Accepted ill-typed union"

  let maxNat := mkApp4 (mkConst `Max.max [.zero]) (mkConst `Nat) (mkConst `Nat.instMax)
    (mkNatLit 3) (mkNatLit 5)
  unless (checked env legacy true maxNat).toOption == some (maxNat, 1) do
    throw <| IO.userError "Changed historical Nat maximum"
  for bad in [maxNat.appFn!, mkApp maxNat y, mkConst `Max.max [.zero],
      mkConst `Nat.instMax, mkConst `SSA.RA.View.instMax, mkConst (op legacy false) [u],
      mkConst (inst legacy true `Set) [u], mkConst (inst legacy false `Finset) [u]] do
    if let .ok _ := (walk legacy true bad).run 0 then
      throw <| IO.userError s!"Accepted unpaired historical operator {bad}"

end SplitPair
