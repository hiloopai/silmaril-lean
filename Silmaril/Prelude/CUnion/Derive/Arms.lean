module

public import Silmaril.Prelude.CUnion.Defs
public meta import Lean.Meta.AppBuilder

/-! Build the lossless, codec-independent constructor decomposition. -/

public meta section
namespace Silmaril.CUnion.Derive
open Lean Meta

def fin (n : Nat) : Expr := mkApp (mkConst ``Fin) (mkNatLit n)

-- Build a dependent table. The same eliminator serves policies, selectors and proofs.
def table (u : Level) (p : Expr) : List Expr → MetaM Expr
  | [] => withLocalDeclD `i (fin 0) fun i =>
      mkLambdaFVars #[i] (mkApp2 (mkConst ``Fin.elim0 [u]) (mkApp p i) i)
  | a :: rest => do
      let n := mkNatLit rest.length
      let next ← withLocalDeclD `i (fin rest.length) fun i =>
        mkLambdaFVars #[i] (mkApp p (mkApp2 (mkConst ``Fin.succ) n i))
      return mkApp4 (mkConst ``Fin.cases [u]) n p a (← table u next rest)

structure Branch where
  members : Expr
  fields : Expr
  get : Expr
  put : Expr
  putGet : Expr

-- Singleton fields stay unwrapped. Tuples associate to the right.
def branch (ctor : Name) (xs : Array Expr) (labels : Array String) : MetaM Branch := do
  let mut tuple := xs.back?.getD (mkConst ``Unit.unit)
  for x in xs.pop.toList.reverse do
    tuple ← mkAppM ``Prod.mk #[x, tuple]
  let fields ← inferType tuple
  let types ← mkAppM ``List.get #[← mkListLit (mkSort 1) (← xs.toList.mapM inferType)]
  let names ← mkAppM ``List.get #[← mkListLit (mkConst ``String) (labels.toList.map mkStrLit)]
  let slots := mkApp3 (mkConst ``CReflect.Slots.ofFin) (mkNatLit xs.size) names types
  let (put, project) ← withLocalDeclD `args fields fun args => do
    let mut tail := args
    let mut parts := #[]
    for i in [:xs.size] do
      if i + 1 == xs.size then
        parts := parts.push tail
      else
        parts := parts.push (← mkAppM ``Prod.fst #[tail])
        tail ← mkAppM ``Prod.snd #[tail]
    let put ← mkLambdaFVars #[args] (mkAppN (mkConst ctor) parts)
    let project ← mkLambdaFVars #[args] (← table 1 types parts.toList)
    return (put, project)
  let members := mkApp3 (mkConst ``ArmMembers.mk) fields slots project
  let refl ← mkEqRefl (mkAppN (mkConst ctor) xs)
  return ⟨members, fields, ← mkLambdaFVars xs tuple, put, ← mkLambdaFVars xs refl⟩

private def cases (name : Name) (u : Level) (motive : Expr) (alts : Array Expr) : MetaM Expr :=
  withLocalDeclD `x (mkConst name) fun x =>
    mkLambdaFVars #[x] (mkAppN (mkApp2 (mkConst (mkCasesOnName name) [u]) motive x) alts)

-- Read the required dependent motive directly from the next field of Arms.mk.
private def motive (partialApp : Expr) : MetaM Expr := do
  let type ← whnf (← inferType partialApp)
  forallBoundedTelescope type.bindingDomain! (some 1) fun xs body => mkLambdaFVars xs body

def reflectedArms (name : Name) (bs : Array Branch) : MetaM Expr := do
  let n := bs.size
  let fields ← mkAppM ``List.get #[← mkListLit (mkSort 1) (bs.toList.map (·.fields))]
  let mk := mkApp4 (mkConst ``Arms.mk) (mkConst name) (mkNatLit n)
    (mkConst (name ++ `variant)) fields
  let mk := mkApp mk (← cases name 1 (← motive mk) (bs.map (·.get)))
  let mk := mkApp mk (← table 1 (← motive mk) (bs.toList.map (·.put)))
  let mk := mkApp mk (← cases name 0 (← motive mk) (bs.map (·.putGet)))
  -- The first inverse reduces on constructors. The second reduces on
  -- indices, using product eta to reassemble the original argument.
  let proofs ← (List.finRange n).mapM fun i =>
    withLocalDeclD `args (mkApp fields (toExpr i)) fun args => do
      let rhs := mkApp4 (mkConst ``Sigma.mk [0,0]) (fin n) fields (toExpr i) args
      mkLambdaFVars #[args] (← mkEqRefl rhs)
  let law ← table 0 (← motive mk) proofs
  return mkApp mk law

def reflectedFields (arms : Expr) (bs : Array Branch) : MetaM Expr := do
  let p ← withLocalDeclD `i (fin bs.size) fun i => do
    let group ← mkAppM ``Arms.Fields #[arms, i]
    mkLambdaFVars #[i] (mkApp (mkConst ``ArmMembers) group)
  table 2 p (bs.toList.map (·.members))

end Silmaril.CUnion.Derive
