module

public import Silmaril.Prelude.CUnion.Derive.Arms

/-! Bind source declarations to the selected tree and to typed child metadata. -/

public meta section
namespace Silmaril.CUnion.Derive
open Lean Meta CReflect

private def next (app : Expr) : MetaM Expr := do
  return (← whnf (← inferType app)).bindingDomain!

private def tabulate (goal : Expr) (n : Nat) (mk : Fin n → Expr → MetaM Expr) : MetaM Expr := do
  let p := mkLambda `i .default (fin n) (← whnf goal).bindingBody!
  let entries ← (List.finRange n).mapM fun i => mk i (mkApp p (toExpr i))
  let u ← getLevel goal
  table u p entries

-- Read the actual placed children. A proof for each name checks the
-- semantic indices against the labels produced by LayoutTree.
private def group (goal : Expr) (n : Nat) : MetaM Expr := do
  let goal ← whnf goal
  let t := goal.getAppArgs[3]!
  let root ← mkAppM ``CReflect.root #[t]
  let node ← whnf root
  unless node.isAppOfArity ``LayoutTree.Tree.record 5 do
    throwError "expected a record at the reflected C union slot"
  let args := node.getAppArgs
  let mk := mkAppN (mkConst ``Group.mk)
    (goal.getAppArgs ++ #[args[2]!, args[4]!, ← mkEqRefl root])
  let names ← tabulate (← next mk) n fun _ eq => do
    let eq ← whnf eq
    unless eq.isAppOfArity ``Eq 3 do throwError "expected a named C union member"
    mkEqRefl eq.getAppArgs[1]!
  return mkApp mk names

private def alternatives (goal : Expr) (counts : Array Nat) : MetaM Expr := do
  let mk := mkAppN (mkConst ``Alternatives.mk) (← whnf goal).getAppArgs
  let mk := mkApp mk (← group (← next mk) counts.size)
  let products ← tabulate (← next mk) counts.size fun i ty => do
    let args := (← whnf ty).getAppArgs
    if counts[i] == 1 then
      return mkApp (mkAppN (mkConst ``Product.direct) args) (← mkEqRefl (mkNatLit 1))
    let grouped := mkAppN (mkConst ``Product.record) args
    return mkApp grouped (← group (← next grouped) counts[i])
  return mkApp mk products

def bindUnion (t abi : Expr) (tag? : Option Expr) (counts : Array Nat) : MetaM Expr := do
  let ids := mkConst ``ScalarABI.CScalar
  let inst ← mkAppOptM ``HasBindingIn.mk #[none, some abi, some t, some ids, none, none, none]
  let goal ← next inst
  let intro ← match tag? with
    | none => pure <| mkAppN (mkConst ``Binding.union) goal.getAppArgs
    | some tag => do
      let env := mkApp (mkAppN (mkConst ``Binding.tagged) goal.getAppArgs) tag
      pure <| mkApp env (← group (← next env) 2)
  return mkApp inst (mkApp intro (← alternatives (← next intro) counts))

private def proveRefl (goal : Expr) : MetaM Expr := do
  let eq ← whnf goal
  unless eq.isAppOfArity ``Eq 3 do throwError "expected equality, got {goal}"
  let lhs := eq.getAppArgs[1]!
  let rhs := eq.getAppArgs[2]!
  unless ← isDefEq lhs rhs do
    throwError "reflected member and its selected provider differ"
  mkEqRefl rhs

private def providers (abi : Expr) (arms : Expr) (fields : Array (Array Expr)) : MetaM Expr := do
  let mk := mkAppN (mkConst ``ArmProviders.mk) arms.getAppArgs
  let values ← tabulate (← next mk) fields.size fun i row =>
    tabulate row fields[i].size fun j _ =>
      mkAppOptM ``Provider.explicit
        #[some fields[i][j], some (mkConst ``ScalarABI.CScalar), none, some abi, none, none]
  let mk := mkApp mk values
  let noneTable ← withLocalDeclD `v (fin fields.size) fun v => do
    let body := (← whnf (← next mk)).bindingBody!.instantiate1 v
    mkLambdaFVars #[v] (← mkAppOptM ``none #[some body.appArg!])
  return mkApp mk noneTable

private def agrees (goal : Expr) (fields : Array (Array Expr)) : MetaM Expr := do
  let mk := mkAppN (mkConst ``And.intro) (← whnf goal).getAppArgs
  let eqs ← tabulate (← next mk) fields.size fun i row =>
    tabulate row fields[i].size fun _ eq => proveRefl eq
  let mk := mkApp mk eqs
  let tuples ← tabulate (← next mk) fields.size fun _ eq => proveRefl eq
  return mkApp mk tuples

/-- Check the declared child trees and the ordered payload type for each arm.
The selected default resolves children in that profile too. -/
def typedUnion (t abi : Expr) (selected : Bool) (tag? : Option Expr)
    (fields : Array (Array Expr)) : MetaM Expr := do
  let ids := mkConst ``ScalarABI.CScalar
  let inst ← if selected then
      mkAppOptM ``CTypeLike.mk #[some t, some ids, none, none, none, none,
        some (← mkAppM ``Profile.explicit #[abi])]
    else mkAppOptM ``CTypeLikeIn.mk #[none, some abi, some t, some ids, none, none, none, none]
  let ty ← whnf (← next inst)
  if let some tag := tag? then
    let header ← mkAppOptM ``Provider.explicit #[some tag, some ids, none, some abi, none, none]
    let arms ← providers abi ty.appArg! fields
    let mk := mkApp inst (← mkAppM ``Prod.mk #[header, arms])
    let proof := mkAppN (mkConst ``And.intro) (← whnf (← next mk)).getAppArgs
    let proof := mkApp proof (← proveRefl (← next proof))
    return mkApp mk (mkApp proof (← agrees (← next proof) fields))
  else
    let mk := mkApp inst (← providers abi ty fields)
    return mkApp mk (← agrees (← next mk) fields)

-- Keep child requirements as parameters. Capturing the low-priority
-- fallback at declaration time would hide later pointer evidence.
private def withChildren (types : List Expr) (body : MetaM Expr) : MetaM Expr := do
  match types with
  | [] => body
  | t :: ts =>
    withLocalDecl `child .instImplicit (mkApp (mkConst ``PointerMeta.Child) t) fun inst => do
      mkLambdaFVars #[inst] (← withChildren ts body)

def children (t : Expr) (tag? : Option Expr) (fields : Array (Array Expr)) : MetaM Expr := do
  let types := (tag?.toList ++ fields.toList.flatMap Array.toList).eraseDups
  withChildren types do
    let child := fun ty => mkAppOptM ``PointerMeta.Child.evidence #[some ty, none]
    let mk ← mkAppOptM ``PointerMeta.Children.mk #[some t, none]
    let evidence ← tabulate (← next mk) fields.size fun i row =>
      tabulate row fields[i].size fun j _ => child fields[i][j]
    let policy ← match tag? with
      | none => pure <| mkConst ``PointerMeta.Policy.payloads
      | some ty => do
        let info ← mkAppOptM ``HasPointerInfo.info #[some ty, some (← child ty)]
        pure <| mkApp (mkConst ``PointerMeta.Policy.tagged) info
    return mkApp2 mk evidence policy

end Silmaril.CUnion.Derive
