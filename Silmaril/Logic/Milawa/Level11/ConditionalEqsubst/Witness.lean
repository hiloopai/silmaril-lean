module

public import Silmaril.Logic.Milawa.Level11.ConditionalEqsubst.Defs
public import Silmaril.Logic.Milawa.Level11.Bridges.Defs
public import Silmaril.Logic.Milawa.Level11.Fertilize.Defs

@[expose] public section

namespace Silmaril.Milawa.Level11.ConditionalEqsubst

def equalNilOrTrue (x y : Term) : Formula :=
  .por (.pequal (equalTerm x y) (.quote .nil)) (.pequal (equalTerm x y) (.quote .truth))

/-- Exact inherited axiom memberships of both pinned tactic compilers. -/
def sourceAxioms : List Formula :=
  [Fertilize.Source.reflexivity (.var "X"), Bridge.Source.equalWhenDiff.formula]

/-- Exact inherited theorem memberships of both pinned tactic compilers. -/
def sourceTheorems : List Formula :=
  let x := Term.var "X"
  let y := Term.var "Y"
  let z := Term.var "Z"
  [Fertilize.Source.equalityComm x y, Fertilize.Source.equalityTrans x y z,
    Fertilize.Source.substituteIntoNotEqual x y z, equalNilOrTrue x y,
    Bridge.Source.notTrueOrNotNil.formula, Bridge.Source.notWhenNotNil.formula]

structure SourceObligations (ctx : Context) : Prop where
  axioms : ∀ f ∈ sourceAxioms, f ∈ ctx.axioms
  theorems : ∀ f ∈ sourceTheorems, f ∈ ctx.theorems

def sourceObligationsOk (ctx : Context) : Bool :=
  sourceAxioms.all (fun f => decide (f ∈ ctx.axioms)) &&
    sourceTheorems.all (fun f => decide (f ∈ ctx.theorems))

structure Environment (ctx : Context) : Prop where
  equalArity : ctx.hasArity "EQUAL" 2 = true
  notArity : ctx.hasArity "NOT" 1 = true
  obligations : SourceObligations ctx

def builderOk (ctx : Context) : Bool :=
  ctx.hasArity "EQUAL" 2 && ctx.hasArity "NOT" 1 && sourceObligationsOk ctx

/-- The ordered child conclusions in the positions selected by the two
source builders. The correctness appeal is always first. -/
def SourceSelection (variant : Variant) (extras : Extras) (old : Goals)
    (children : List Level1.Appeal) : Prop :=
  matchesGoals [correctness extras] (children.take 1) = true ∧
  match variant, old with
  | .first, [] => False
  | .first, first :: rest =>
    matchesGoals [applicable extras first] ((children.drop 1).take 1) = true ∧
    matchesGoals [replaced extras first] ((children.drop 2).take 1) = true ∧
    matchesGoals rest (children.drop 3) = true
  | .all, _ =>
    matchesGoals (old.map (applicable extras)) ((children.drop 1).take old.length) = true ∧
    matchesGoals (old.map (replaced extras)) ((children.drop 1).drop old.length) = true

end Silmaril.Milawa.Level11.ConditionalEqsubst
