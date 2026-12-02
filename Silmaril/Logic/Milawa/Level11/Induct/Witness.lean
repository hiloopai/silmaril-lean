module

public import Silmaril.Logic.Milawa.Level11.Induct.Defs

@[expose] public section

namespace Silmaril.Milawa.Level11.Induct

namespace FormulaAxioms

def nilTerm : Term := .quote .nil
def truthTerm : Term := .quote .truth

def reflexivity (x : Term) : Formula := .pequal x x

def equality (x₁ y₁ x₂ y₂ : Term) : Formula :=
  .por (.pnot (.pequal x₁ y₁)) (.por (.pnot (.pequal x₂ y₂))
    (.por (.pnot (.pequal x₁ x₂)) (.pequal y₁ y₂)))

def truthNotNil : Formula := literal truthTerm

def equalWhenSame (x y : Term) : Formula :=
  .por (.pnot (.pequal x y)) (.pequal (equalTerm x y) truthTerm)

def equalWhenDiff (x y : Term) : Formula :=
  .por (.pequal x y) (.pequal (equalTerm x y) nilTerm)

def ifWhenNil (x y z : Term) : Formula :=
  .por (literal x) (.pequal (ifTerm x y z) z)

def ifWhenNotNil (x y z : Term) : Formula :=
  .por (.pequal x nilTerm) (.pequal (ifTerm x y z) y)

end FormulaAxioms

/-- Axiom memberships inherited by the pinned `tactic.induct-compile`. -/
def sourceAxioms : List Formula :=
  let x := Term.var "X"
  let y := Term.var "Y"
  let z := Term.var "Z"
  [FormulaAxioms.reflexivity x,
    FormulaAxioms.equalWhenSame x y,
    FormulaAxioms.equalWhenDiff x y,
    FormulaAxioms.ifWhenNil x y z,
    FormulaAxioms.ifWhenNotNil x y z]

namespace SourceTheorems

def equalityComm (x y : Term) : Formula := .por (.pnot (.pequal x y)) (.pequal y x)

def equalityTrans (x y z : Term) : Formula :=
  .por (.pnot (.pequal x y)) (.por (.pnot (.pequal y z)) (.pequal x z))

def ifWhenSame (x y z : Term) : Formula :=
  .por (.pnot (.pequal y z)) (.pequal (ifTerm x y z) y)

def notTruthOrNotNil (x : Term) : Formula :=
  .por (.pnot (.pequal x FormulaAxioms.truthTerm)) (literal x)

end SourceTheorems

/-- Theorem memberships inherited by the pinned `tactic.induct-compile`. -/
def sourceTheorems : List Formula :=
  let x := Term.var "X"
  let y := Term.var "Y"
  let z := Term.var "Z"
  [SourceTheorems.equalityComm x y, SourceTheorems.equalityTrans x y z,
    SourceTheorems.ifWhenSame x y z, SourceTheorems.notTruthOrNotNil x]

structure SourceObligations (ctx : Context) : Prop where
  axioms : ∀ f ∈ sourceAxioms, f ∈ ctx.axioms
  theorems : ∀ f ∈ sourceTheorems, f ∈ ctx.theorems

def sourceObligationsOk (ctx : Context) : Bool :=
  sourceAxioms.all (fun f => decide (f ∈ ctx.axioms)) &&
    sourceTheorems.all (fun f => decide (f ∈ ctx.theorems))

/-- Primitive formulas used to derive the bridge lemmas in a standalone context. -/
def formulaAxioms : List Formula :=
  sourceAxioms ++
    [FormulaAxioms.equality (.var "X1") (.var "Y1") (.var "X2") (.var "Y2"),
      FormulaAxioms.truthNotNil]

/-- Same-context facts consumed by the formula compiler. The source wrapper
provides the bridge theorems. The standalone compiler can derive them. -/
structure FormulaEnvironment (ctx : Context) : Type where
  ifArity : ctx.hasArity "IF" 3 = true
  equalArity : ctx.hasArity "EQUAL" 2 = true
  axioms : ∀ f ∈ sourceAxioms, f ∈ ctx.axioms
  equalityTrans : Level1.Appeal
  transChecked : Level1.level.Accepts ctx equalityTrans
    (SourceTheorems.equalityTrans (.var "X") (.var "Y") (.var "Z"))
  notTruthOrNotNil : Level1.Appeal
  notTruthChecked : Level1.level.Accepts ctx notTruthOrNotNil (SourceTheorems.notTruthOrNotNil (.var "X"))

/-- Builder requirements come from the source formula compiler and the
induction builder's arity hypotheses. The local source validator is independent. -/
def builderOk (ctx : Context) : Bool :=
  ctx.hasArity "IF" 3 && ctx.hasArity "EQUAL" 2 &&
    ctx.hasArity "ORDP" 1 && ctx.hasArity "ORD<" 2 &&
    formulaAxioms.all (fun f => decide (f ∈ ctx.axioms))

end Silmaril.Milawa.Level11.Induct
