module

public import Silmaril.Logic.Milawa.Level3.Defs

/-!
The pinned LEVEL3.PROOFP wrapper checks the obligations collected by the builder
generator and four fixed arities before entering the recursive proof checker.
-/

public section

namespace Silmaril.Milawa.Level3

local notation "x" => Term.var "X"
local notation "y" => Term.var "Y"
local notation "z" => Term.var "Z"
local notation "nil" => Term.quote Object.nil
local notation "truth" => Term.quote Object.truth
local notation "equal(" a "," b ")" => Term.call "EQUAL" (Arguments.ofList [a, b])
local notation "iff(" a "," b ")" => Term.call "IFF" (Arguments.ofList [a, b])
local notation "neg(" a ")" => Term.call "NOT" (Arguments.ofList [a])
local notation "ifTerm(" a "," b "," c ")" => Term.call "IF" (Arguments.ofList [a, b, c])
local infix:65 " ≐ " => Formula.pequal
local infixr:50 " ⋎ " => Formula.por
local prefix:68 "∼" => Formula.pnot

/-- Source axiom formulas used by the Level 3 wrapper, in export order. -/
@[expose] def requiredAxioms : List Formula :=
  [(x ≐ y) ⋎ (equal(x, y) ≐ nil),
   ∼(x ≐ y) ⋎ (equal(x, y) ≐ truth),
   (x ≐ nil) ⋎ (ifTerm(x, y, z) ≐ y),
   ∼(x ≐ nil) ⋎ (ifTerm(x, y, z) ≐ z),
   x ≐ x]

/-- Source theorem formulas used by the Level 3 wrapper, in export order. -/
@[expose] def requiredTheorems : List Formula :=
  [∼(x ≐ y) ⋎ (y ≐ x),
   (x ≐ y) ⋎ ∼(z ≐ x) ⋎ ∼(z ≐ y),
   (equal(x, y) ≐ nil) ⋎ (equal(x, y) ≐ truth),
   equal(x, y) ≐ equal(y, x),
   ∼(equal(x, y) ≐ truth) ⋎ ∼(equal(y, z) ≐ truth) ⋎ (equal(x, z) ≐ truth),
   equal(x, x) ≐ truth,
   (x ≐ nil) ⋎ (iff(x, truth) ≐ truth),
   ∼(x ≐ nil) ⋎ (iff(x, truth) ≐ nil),
   (iff(x, y) ≐ nil) ⋎ (iff(x, y) ≐ truth),
   iff(x, y) ≐ iff(y, x),
   ∼(x ≐ y) ⋎ ∼(y ≐ z) ⋎ (x ≐ z),
   ∼(iff(x, y) ≐ truth) ⋎ ∼(iff(y, z) ≐ truth) ⋎ (iff(x, z) ≐ truth),
   ∼(x ≐ y) ⋎ (iff(x, y) ≐ truth),
   ∼(equal(x, y) ≐ truth) ⋎ (iff(x, y) ≐ truth),
   iff(x, x) ≐ truth,
   ∼(x ≐ nil) ⋎ (neg(x) ≐ truth),
   ∼(x ≐ truth) ⋎ ∼(x ≐ nil),
   (x ≐ nil) ⋎ (neg(x) ≐ nil),
   ∼(neg(x) ≐ nil) ⋎ (iff(x, truth) ≐ truth)]

@[expose] def requiredArities : ArityTable :=
  [("NOT", 1), ("EQUAL", 2), ("IFF", 2), ("IF", 3)]

@[expose] def checkContext (ctx : Context) : Bool :=
  requiredAxioms.all (fun f => decide (f ∈ ctx.axioms)) &&
  requiredTheorems.all (fun f => decide (f ∈ ctx.theorems)) &&
  requiredArities.all (fun (name, arity) => ctx.hasArity name arity)

/-- The source wrapper's structural table memberships and first-binding arities. -/
structure SourceContext (ctx : Context) : Prop where
  axioms : ∀ f ∈ requiredAxioms, f ∈ ctx.axioms
  theorems : ∀ f ∈ requiredTheorems, f ∈ ctx.theorems
  arities : ∀ entry ∈ requiredArities, ctx.arities.lookup entry.1 = some entry.2

end Silmaril.Milawa.Level3
