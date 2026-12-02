module

public import Silmaril.Logic.Milawa.Level1.Defs

/-! Syntactic inputs to the Milawa clause proof builders. -/

@[expose] public section

namespace Silmaril.Milawa.Builders

abbrev TermOK (ctx : Context) (term : Term) : Prop :=
  term.wellFormed ctx.hasArity (fun _ => true) = true

abbrev FormulaOK (ctx : Context) (f : Formula) : Prop :=
  f.wellFormed ctx.hasArity = true

def nilTerm : Term := .quote .nil

def ifTerm (test yes no : Term) : Term :=
  .call "IF" (.cons test (.cons yes (.cons no .nil)))

def literal (t : Term) : Formula := .pnot (.pequal t nilTerm)

def clauseFormula : List Term → Option Formula
  | [] => none
  | a :: rest => some (Level1.disjoin (literal a) (rest.map literal))

/-- An explicitly grouped disjunction. A leaf may itself be a disjunction. -/
inductive Disjunction where
  | leaf (formula : Formula)
  | join (left right : Disjunction)

def Disjunction.formula : Disjunction → Formula
  | .leaf f => f
  | .join l r => .por l.formula r.formula

def Disjunction.leaves : Disjunction → List Formula
  | .leaf f => [f]
  | .join l r => l.leaves ++ r.leaves

def Disjunction.ofList (head : Formula) : List Formula → Disjunction
  | [] => .leaf head
  | next :: tail => .join (.leaf head) (ofList next tail)

/-- The four primitive arities checked by the Level 6 and Level 7 wrappers. -/
structure NormalArities (ctx : Context) : Prop where
  notArity : ctx.hasArity "NOT" 1 = true
  equalArity : ctx.hasArity "EQUAL" 2 = true
  iffArity : ctx.hasArity "IFF" 2 = true
  ifArity : ctx.hasArity "IF" 3 = true

/- Source schemas from ACL2 8.7 build/axioms.lisp and build/pequal.lisp. -/
namespace Source

abbrev x : Term := .var "X"
abbrev y : Term := .var "Y"
abbrev z : Term := .var "Z"

def reflexivity : Formula := .pequal x x

def symmetry : Formula := .por (.pnot (.pequal x y)) (.pequal y x)

def transitivity : Formula := .por (.pnot (.pequal x y))
  (.por (.pnot (.pequal y z)) (.pequal x z))

def ifNil : Formula := .por (literal x) (.pequal (ifTerm x y z) z)

def ifNotNil : Formula := .por (.pequal x nilTerm) (.pequal (ifTerm x y z) y)

end Source

/-- Exact reusable equality entries from the source's axiom and theorem lists. -/
structure EqualityBasis (ctx : Context) : Prop where
  reflexivity : Source.reflexivity ∈ ctx.axioms
  symmetry : Source.symmetry ∈ ctx.theorems
  transitivity : Source.transitivity ∈ ctx.theorems

/-- Pair argument spines pointwise by Level 1 equality under a shared disjunct. -/
inductive EqArgs (ctx : Context) (p : Formula) : Arguments → Arguments → Prop where
  | nil : EqArgs ctx p .nil .nil
  | cons {a b : Term} {as bs : Arguments} :
      Level1.Derives ctx (.por p (.pequal a b)) → EqArgs ctx p as bs →
        EqArgs ctx p (.cons a as) (.cons b bs)

end Silmaril.Milawa.Builders
