module

public import Silmaril.Logic.Milawa.Level8.Inference.Defs

@[expose] public section

namespace Silmaril.Milawa.Level8.EqTrace

open Level1 (Appeal)
open Inference

local infixr:65 " ⋎ " => Formula.por
local prefix:75 "∼" => Formula.pnot

def binaryCongruenceFormula (name : String) (a b x y : Term) : Formula :=
  ∼(.pequal a b) ⋎ ∼(.pequal x y) ⋎ .pequal (binary name a x) (binary name b y)

def baseEqualFormula (a b : Object) : Formula :=
  .pequal (binary "EQUAL" (.quote a) (.quote b)) (.quote (Object.bool (a == b)))

/-- A fixed Level 1 proof recipe indexed by its conclusion. The recipe exposes
the contextual inputs to its primitive rules. -/
inductive Recipe : Formula → Type where
  | axiomLeaf (f : Formula) : Recipe f
  | theoremLeaf (f : Formula) : Recipe f
  | inst {f : Formula} (sigma : Substitution) (p : Recipe f) : Recipe (f.substitute sigma)
  | excludedMiddle (f : Formula) : Recipe (∼f ⋎ f)
  | expand (a : Formula) {b : Formula} (p : Recipe b) : Recipe (a ⋎ b)
  | expandRight (b : Formula) {a : Formula} (p : Recipe a) : Recipe (a ⋎ b)
  | commute {a b : Formula} (p : Recipe (a ⋎ b)) : Recipe (b ⋎ a)
  | associate {a b c : Formula} (p : Recipe (a ⋎ b ⋎ c)) : Recipe ((a ⋎ b) ⋎ c)
  | cut {a b c : Formula} (p : Recipe (a ⋎ b)) (q : Recipe (∼a ⋎ c)) : Recipe (b ⋎ c)
  | consume (common : Option Formula) (a b : Formula) (negated : Bool)
      (fact : Recipe (under common (if negated then ∼a else a)))
      (implication : Recipe (under common ((if negated then a else ∼a) ⋎ b))) :
      Recipe (under common b)
  | binaryCongruence (name : String) (a b x y : Term) :
      Recipe (binaryCongruenceFormula name a b x y)
  | baseEqual (a b : Object) :
      Recipe (baseEqualFormula a b)

def Recipe.appeal : {f : Formula} → Recipe f → Appeal
  | _, .axiomLeaf f => node .axiom f
  | _, .theoremLeaf f => node .theorem f
  | _, .inst sigma p => instantiate sigma p.appeal
  | _, .excludedMiddle f => node .propositionalSchema (∼f ⋎ f)
  | _, .expand a p => Inference.expand a p.appeal
  | _, .expandRight b p => Inference.expandRight b p.appeal
  | _, @Recipe.commute a b p => Inference.commute a b p.appeal
  | _, @Recipe.associate a b c p => assoc a b c p.appeal
  | _, @Recipe.cut _ b c p q => Inference.cut b c p.appeal q.appeal
  | _, .consume common a b negated fact implication =>
    Inference.consume common a b negated fact.appeal implication.appeal
  | _, .binaryCongruence name a b x y => node .functionalEquality (binaryCongruenceFormula name a b x y)
  | _, .baseEqual a b => node .baseEval (baseEqualFormula a b)

/-- Membership of source facts, substitution syntax and well-formedness
at the primitive rule sites which introduce formulas. -/
def Recipe.inputsOk (ctx : Context) : {f : Formula} → Recipe f → Bool
  | _, .axiomLeaf f => decide (f ∈ ctx.axioms) && f.wellFormed ctx.hasArity
  | _, .theoremLeaf f => decide (f ∈ ctx.theorems) && f.wellFormed ctx.hasArity
  | _, @Recipe.inst f sigma p =>
    substitutionOk sigma && (f.substitute sigma).wellFormed ctx.hasArity && p.inputsOk ctx
  | _, .excludedMiddle f => f.wellFormed ctx.hasArity
  | _, .expand a p => a.wellFormed ctx.hasArity && p.inputsOk ctx
  | _, .expandRight b p => b.wellFormed ctx.hasArity && p.inputsOk ctx
  | _, .commute p => p.inputsOk ctx
  | _, .associate p => p.inputsOk ctx
  | _, .cut p q => p.inputsOk ctx && q.inputsOk ctx
  | _, .consume _ _ _ _ fact implication => fact.inputsOk ctx && implication.inputsOk ctx
  | _, .binaryCongruence name a b x y => (binaryCongruenceFormula name a b x y).wellFormed ctx.hasArity
  | _, .baseEqual .. => ctx.hasArity "EQUAL" 2

def Recipe.under (common : Option Formula) {f : Formula} (p : Recipe f) :
    Recipe (Level8.under common f) :=
  match common with
  | none => p
  | some disjunct => .expand disjunct p

/-- Enlarge the left disjunct by inserting a formula after it. -/
def Recipe.insert {a f : Formula} (b : Formula) (p : Recipe (a ⋎ f)) :
    Recipe ((a ⋎ b) ⋎ f) :=
  .associate (.commute (.associate (.expand b (.commute p))))

end Silmaril.Milawa.Level8.EqTrace
