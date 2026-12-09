module

public import Silmaril.Logic.Milawa.Level11.Elim.Defs
public import Silmaril.Logic.Milawa.Level11.Fertilize.Defs

@[expose] public section

namespace Silmaril.Milawa.Level11.Elim

def reassembled (x : Term) : Term := consTerm (unary "CAR" x) (unary "CDR" x)

/-- Simultaneously instantiate the two names chosen by the source selector. -/
def specializer (choice : Selection) : Substitution :=
  [(choice.carName, unary "CAR" (.var choice.name)), (choice.cdrName, unary "CDR" (.var choice.name))]

def consOfCarAndCdr : Formula :=
  let x := Term.var "X"
  .por (.pequal (unary "CONSP" x) (.quote .nil)) (.pequal (reassembled x) x)

def equalReflexivity : Formula :=
  let x := Term.var "X"
  .pequal (.call "EQUAL" (.cons x (.cons x .nil))) (.quote .truth)

def equalSymmetry : Formula :=
  let x := Term.var "X"
  let y := Term.var "Y"
  .pequal (.call "EQUAL" (.cons x (.cons y .nil))) (.call "EQUAL" (.cons y (.cons x .nil)))

/-- Exact transitive memberships of both source ELIM compilers. -/
def sourceAxioms : List Formula := [consOfCarAndCdr, Fertilize.Source.reflexivity (.var "X")]

def sourceTheorems : List Formula :=
  let x := Term.var "X"
  let y := Term.var "Y"
  let z := Term.var "Z"
  [Fertilize.Source.equalityComm x y, Fertilize.Source.equalityTrans x y z,
    Fertilize.Source.substituteIntoNotEqual x y z, equalReflexivity, equalSymmetry]

structure SourceObligations (ctx : Context) : Prop where
  axioms : ∀ f ∈ sourceAxioms, f ∈ ctx.axioms
  theorems : ∀ f ∈ sourceTheorems, f ∈ ctx.theorems

def sourceObligationsOk (ctx : Context) : Bool :=
  sourceAxioms.all (fun f => ctx.axioms.contains f) &&
    sourceTheorems.all (fun f => ctx.theorems.contains f)

structure Environment (ctx : Context) : Prop where
  carArity : ctx.hasArity "CAR" 1 = true
  cdrArity : ctx.hasArity "CDR" 1 = true
  conspArity : ctx.hasArity "CONSP" 1 = true
  consArity : ctx.hasArity "CONS" 2 = true
  obligations : SourceObligations ctx

/-- FIRST returns the original appeal tail after consuming its one or two
head children. ALL has no untreated suffix. -/
def FirstTail (variant : Variant) (names : Names) (old : Goals)
    (children prior : List Level1.Appeal) : Prop :=
  match variant, old with
  | .first, head :: _ => prior.drop 1 = children.drop (clauseGoals names head).length
  | _, _ => True

end Silmaril.Milawa.Level11.Elim
