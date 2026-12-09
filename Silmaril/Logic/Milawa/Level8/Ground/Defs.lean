module

public import Silmaril.Logic.Milawa.Level8.Ground.Evaluator.Defs
public import Silmaril.Logic.Milawa.Level8.Inference.Defs

/-! The GROUND trace leaf and the explicit context required by its Level 1 recipe. -/

@[expose] public section

namespace Silmaril.Milawa.Level8.Ground

/-- The GROUND tag, natural depth extras and empty subtrace list are typed. -/
structure Step where
  header : TraceHeader
  depth : Nat
  deriving Repr

/-- The output of the recognizer carries the exact source RHS comparison. -/
structure Step.Result (ctx : Context) (step : Step) where
  value : Object
  evaluated : Evaluation ctx step.header.lhs value
  formed : step.header.atbl ctx = true
  resultEq : step.header.rhs = resultTerm step.header.iffp value

def Step.evaluate (step : Step) (ctx : Context) : Option (step.Result ctx) := do
  if formed : step.header.atbl ctx = true then
    let result ← recognize ctx step.depth step.header.lhs step.header.rhs step.header.iffp
    return ⟨result.value, result.evaluated, formed, result.resultEq⟩
  else none

def Step.sourceGuard (step : Step) (ctx : Context) : Bool :=
  (step.evaluate ctx).isSome

def ifWhenNil : Formula :=
  let x := Term.var "X"
  let y := Term.var "Y"
  let z := Term.var "Z"
  .por (literal x) (.pequal (ifTerm x y z) z)

def ifWhenNonNil : Formula :=
  let x := Term.var "X"
  let y := Term.var "Y"
  let z := Term.var "Z"
  .por (.pequal x nilTerm) (.pequal (ifTerm x y z) y)

def iffTWhenNonNil : Formula :=
  let x := Term.var "X"
  .por (.pequal x nilTerm) (relation true x truthTerm)

def substituteIntoNotPequal : Formula :=
  let x := Term.var "X"
  let y := Term.var "Y"
  let z := Term.var "Z"
  .por (.pequal x y) (.por (.pnot (.pequal z x)) (.pnot (.pequal z y)))

/-- Exact formulas used by the Level 1 construction. The recipe checks these
up front, even when a particular input needs only a subset. -/
structure ProofFacts (ctx : Context) : Prop where
  equalArity : ctx.hasArity "EQUAL" 2 = true
  iffArity : ctx.hasArity "IFF" 2 = true
  ifArity : ctx.hasArity "IF" 3 = true
  reflexivity : pequalReflexivity ∈ ctx.axioms
  symmetry : pequalCommutativity ∈ ctx.theorems
  transitivity : transitivityOfPequal ∈ ctx.theorems
  equalWhenSame : equalWhenSame ∈ ctx.axioms
  iffFromPequal : iffFromPequal ∈ ctx.theorems
  notTOrNotNil : Inference.notTOrNotNil ∈ ctx.theorems
  substituteIntoNotPequal : substituteIntoNotPequal ∈ ctx.theorems
  ifWhenNil : ifWhenNil ∈ ctx.axioms
  ifWhenNonNil : ifWhenNonNil ∈ ctx.axioms
  iffTWhenNonNil : iffTWhenNonNil ∈ ctx.theorems

def proofFactsGuard (ctx : Context) : Bool :=
  ctx.hasArity "EQUAL" 2 && ctx.hasArity "IFF" 2 && ctx.hasArity "IF" 3 &&
    decide (pequalReflexivity ∈ ctx.axioms) &&
    decide (pequalCommutativity ∈ ctx.theorems) &&
    decide (transitivityOfPequal ∈ ctx.theorems) &&
    decide (equalWhenSame ∈ ctx.axioms) &&
    decide (iffFromPequal ∈ ctx.theorems) &&
    decide (Inference.notTOrNotNil ∈ ctx.theorems) &&
    decide (substituteIntoNotPequal ∈ ctx.theorems) &&
    decide (ifWhenNil ∈ ctx.axioms) && decide (ifWhenNonNil ∈ ctx.axioms) &&
    decide (iffTWhenNonNil ∈ ctx.theorems)

def level : Level Step where
  check ctx step :=
    if proofFactsGuard ctx && step.sourceGuard ctx then some step.header.formula else none

end Silmaril.Milawa.Level8.Ground
