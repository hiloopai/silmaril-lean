module

public import Silmaril.Logic.Milawa.Level11.Goals.Replacement

@[expose] public section

namespace Silmaril.Milawa.Level11.Fertilize

/-- The two decoded fields of `TACTIC.FERTILIZE`. -/
structure Extras where
  target : Term
  replacement : Term

def negativeEquality (a b : Term) : Term :=
  unary "NOT" (.call "EQUAL" (.cons a (.cons b .nil)))

/-- The pinned `tactic.fertilize-okp` after decoding the tactic tag and tuple. -/
def shapeOk (extras : Extras) (old current : Goals) : Bool :=
  match old with
  | [] => false
  | first :: rest =>
      let a := extras.target
      let b := extras.replacement
      a.syntaxOk && b.syntaxOk &&
        (first.contains (negativeEquality a b) || first.contains (negativeEquality b a)) &&
        (current == first.map (replaceTerm a b) :: rest)

def envOk (ctx : Context) (extras : Extras) : Bool :=
  termAt ctx extras.target && termAt ctx extras.replacement

def sourceStepOk (ctx : Context) (extras : Extras) (old current : Goals) : Bool :=
  shapeOk extras old current && envOk ctx extras && goalsOk ctx old && goalsOk ctx current

namespace Source

def reflexivity (x : Term) : Formula := .pequal x x

def equalityComm (x y : Term) : Formula := .por (.pnot (.pequal x y)) (.pequal y x)

def equalityTrans (x y z : Term) : Formula :=
  .por (.pnot (.pequal x y)) (.por (.pnot (.pequal y z)) (.pequal x z))

def substituteIntoNotEqual (x y z : Term) : Formula :=
  .por (.pequal x y) (.por (.pnot (.pequal z x)) (.pnot (.pequal z y)))

def hypothesis (x y : Term) : Formula := .por (literal (negativeEquality x y)) (.pequal x y)

end Source

/-- The exact table memberships of `tactic.fertilize-compile`. -/
def sourceAxioms : List Formula := [Source.reflexivity (.var "X")]

def sourceTheorems : List Formula :=
  let x := Term.var "X"
  let y := Term.var "Y"
  let z := Term.var "Z"
  [Source.hypothesis x y, Source.equalityComm x y, Source.equalityTrans x y z,
    Source.substituteIntoNotEqual x y z]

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

/-- The table facts shared by replacement congruence and clause transport.
They are inherited by both FERTILIZE and the conditional substitution builders. -/
structure TransportFacts (ctx : Context) : Prop where
  reflexivity : Source.reflexivity (.var "X") ∈ ctx.axioms
  commutativity : Source.equalityComm (.var "X") (.var "Y") ∈ ctx.theorems
  transitivity : Source.equalityTrans (.var "X") (.var "Y") (.var "Z") ∈ ctx.theorems
  substituteIntoNotEqual : Source.substituteIntoNotEqual (.var "X") (.var "Y") (.var "Z") ∈ ctx.theorems

def builderOk (ctx : Context) : Bool :=
  ctx.hasArity "EQUAL" 2 && ctx.hasArity "NOT" 1 && sourceObligationsOk ctx

end Silmaril.Milawa.Level11.Fertilize
