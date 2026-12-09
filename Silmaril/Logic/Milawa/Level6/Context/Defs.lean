module

public import Silmaril.Logic.Milawa.Builders.Defs

/-! The formula and arity tests of the ACL2 8.7 Level 6 proof wrapper. -/

@[expose] public section

namespace Silmaril.Milawa.Level6

open Builders

namespace Source

open Builders.Source (x y z)

local infix:64 " ≐ " => Formula.pequal
local infixr:55 " ⋎ " => Formula.por
local prefix:65 "∼" => Formula.pnot

abbrev t : Term := .quote .truth
abbrev n : Term := nilTerm

def call (name : String) (args : List Term) : Term := .call name (.ofList args)
def neg (a : Term) : Term := call "NOT" [a]
def equal (a b : Term) : Term := call "EQUAL" [a, b]
def iff (a b : Term) : Term := call "IFF" [a, b]
def related (name : String) (a b : Term) : Formula := call name [a, b] ≐ t

def equalWhenDiff : Formula := (x ≐ y) ⋎ (equal x y ≐ n)
def equalWhenSame : Formula := ∼(x ≐ y) ⋎ (equal x y ≐ t)
def definitionOfNot : Formula := neg x ≐ ifTerm x n t
def neqSubstitution : Formula := (x ≐ y) ⋎ ∼(z ≐ x) ⋎ ∼(z ≐ y)
def notWhenNil : Formula := literal x ⋎ (neg x ≐ t)
def notTOrNotNil : Formula := ∼(x ≐ t) ⋎ literal x
def notWhenNotNil : Formula := (x ≐ n) ⋎ (neg x ≐ n)

def standardizeNil (operator : String) (nilOnLeft : Bool) : Formula :=
  call operator (if nilOnLeft then [n, x] else [x, n]) ≐ neg x

def auxSplit (negative : Bool) : Formula :=
  let signed := fun term => literal (if negative then neg term else term)
  ∼(literal (neg x) ⋎ signed y) ⋎ ∼(literal x ⋎ signed z) ⋎ signed (ifTerm x y z)

def ifReduxNil : Formula := ifTerm n y z ≐ z

abbrev x₁ : Term := .var "X1"
abbrev x₂ : Term := .var "X2"
abbrev y₁ : Term := .var "Y1"
abbrev y₂ : Term := .var "Y2"
abbrev z₁ : Term := .var "Z1"
abbrev z₂ : Term := .var "Z2"

def specialNil (name : String) : Formula :=
  ∼(related "IFF" x₁ n) ⋎ ∼(related name z₁ z₂) ⋎ related name (ifTerm x₁ y₁ z₁) z₂

def specialTrue (name : String) : Formula :=
  ∼(related "IFF" x₁ x₂) ⋎ (x₂ ≐ n) ⋎
    ∼(related name y₁ y₂) ⋎ related name (ifTerm x₁ y₁ z₁) y₂

def branchAgreement (name : String) (yes₁ yes₂ no₁ no₂ lhs rhs : Term) : Formula :=
  ∼(related "IFF" x₁ x₂) ⋎ ∼(literal (neg x₂) ⋎ related name yes₁ yes₂) ⋎
    ∼(literal x₂ ⋎ related name no₁ no₂) ⋎ related name lhs rhs

def combined (name : String) : Formula :=
  branchAgreement name y₁ y₂ z₁ z₂ (ifTerm x₁ y₁ z₁) (ifTerm x₂ y₂ z₂)

def sameBranch (name : String) : Formula :=
  let w := Term.var "W"
  branchAgreement name y w z w (ifTerm x₁ y z) w

def axiomGates : List Formula :=
  [definitionOfNot, equalWhenDiff, equalWhenSame, Builders.Source.ifNotNil,
    Builders.Source.ifNil, Builders.Source.reflexivity]

def casesLemma : Formula :=
  let a := Term.var "A"
  ∼((x ≐ n) ⋎ (a ≐ y)) ⋎ ∼(literal x ⋎ (a ≐ z)) ⋎ (a ≐ ifTerm x y z)

def equalReflexivity : Formula := related "EQUAL" x x
def iffReflexivity : Formula := related "IFF" x x
def iffTWhenNil : Formula := literal x ⋎ (iff x t ≐ n)
def iffTWhenNotNil : Formula := (x ≐ n) ⋎ related "IFF" x t
def iffTransitivity : Formula :=
  ∼(related "IFF" x y) ⋎ ∼(related "IFF" y z) ⋎ related "IFF" x z
def iffFromPequal : Formula := ∼(x ≐ y) ⋎ related "IFF" x y
def notOfNotUnderIff : Formula := related "IFF" (neg (neg x)) x

def level3TheoremGates : List Formula :=
  [Builders.Source.symmetry, neqSubstitution,
   (equal x y ≐ n) ⋎ (equal x y ≐ t),
   equal x y ≐ equal y x,
   ∼(related "EQUAL" x y) ⋎ ∼(related "EQUAL" y z) ⋎ related "EQUAL" x z,
   equalReflexivity, iffTWhenNotNil, iffTWhenNil,
   (iff x y ≐ n) ⋎ (iff x y ≐ t),
   iff x y ≐ iff y x,
   Builders.Source.transitivity,
   iffTransitivity, iffFromPequal,
   ∼(related "EQUAL" x y) ⋎ related "IFF" x y,
   iffReflexivity,
   notWhenNil, notTOrNotNil, notWhenNotNil,
   literal (neg x) ⋎ related "IFF" x t]

def level4TheoremGates : List Formula :=
  [standardizeNil "EQUAL" true, standardizeNil "EQUAL" false,
   standardizeNil "IFF" true, standardizeNil "IFF" false,
   auxSplit false, auxSplit true,
   casesLemma, ifReduxNil,
   ∼(related "IFF" x t) ⋎ (neg x ≐ n),
   ∼(y ≐ z) ⋎ (ifTerm x y z ≐ y)]

def level5TheoremGates : List Formula :=
  [∼(related "IFF" n t), iff (neg x) x ≐ n, ∼(neg x ≐ x),
   specialNil "EQUAL", specialNil "IFF", specialTrue "EQUAL", specialTrue "IFF",
   combined "EQUAL", combined "IFF", sameBranch "EQUAL", sameBranch "IFF"]

def theoremGates : List Formula :=
  notOfNotUnderIff :: level5TheoremGates ++ level4TheoremGates ++ level3TheoremGates

end Source

/-- Typed contexts supply the source map shape by construction. The listed
obligations name exact formulas in their respective tables. -/
structure SourceContext (ctx : Context) : Prop where
  hasAxiom : ∀ f ∈ Source.axiomGates, f ∈ ctx.axioms
  hasTheorem : ∀ f ∈ Source.theoremGates, f ∈ ctx.theorems
  arities : NormalArities ctx

def checkContext (ctx : Context) : Bool :=
  Source.axiomGates.all (fun f => decide (f ∈ ctx.axioms)) &&
  Source.theoremGates.all (fun f => decide (f ∈ ctx.theorems)) &&
  ctx.hasArity "NOT" 1 && ctx.hasArity "EQUAL" 2 && ctx.hasArity "IFF" 2 && ctx.hasArity "IF" 3

end Silmaril.Milawa.Level6
