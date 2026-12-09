module

public import Silmaril.Logic.Milawa.Level5.Propositional.Defs

/-! The formula memberships in the pinned Level 5 wrapper. The source names in
the comments identify the zero-argument ACL2 definitions of these formulas. -/

@[expose] public section

namespace Silmaril.Milawa.Level5

namespace Source

open Formula (pequal pnot por)

local notation "x" => Term.var "X"
local notation "y" => Term.var "Y"
local notation "z" => Term.var "Z"
local notation "w" => Term.var "W"
local notation "a" => Term.var "A"
local notation "x1" => Term.var "X1"
local notation "x2" => Term.var "X2"
local notation "y1" => Term.var "Y1"
local notation "y2" => Term.var "Y2"
local notation "z1" => Term.var "Z1"
local notation "z2" => Term.var "Z2"

-- axiom-equal-when-diff
def axiomEqualWhenDiff : Formula :=
  por (pequal x y) (pequal (call "EQUAL" [x, y]) nil)

-- axiom-equal-when-same
def axiomEqualWhenSame : Formula :=
  por (pnot (pequal x y)) (equation "EQUAL" x y)

-- axiom-if-when-nil
def axiomIfWhenNil : Formula :=
  por (literal x) (pequal (call "IF" [x, y, z]) z)

-- axiom-if-when-not-nil
def axiomIfWhenNotNil : Formula :=
  por (pequal x nil) (pequal (call "IF" [x, y, z]) y)

-- axiom-reflexivity
def axiomReflexivity : Formula :=
  pequal x x

-- clause.cases-lemma
def clauseCasesLemma : Formula :=
  por (pnot (por (pequal x nil) (pequal a y)))
    (por (pnot (por (literal x) (pequal a z))) (pequal a (call "IF" [x, y, z])))

-- clause.theorem-aux-split-negative
def clauseTheoremAuxSplitNegative : Formula :=
  por (pnot (por (literal (call "NOT" [x])) (literal (call "NOT" [y]))))
    (por (pnot (por (literal x) (literal (call "NOT" [z]))))
      (literal (call "NOT" [call "IF" [x, y, z]])))

-- clause.theorem-aux-split-positive
def clauseTheoremAuxSplitPositive : Formula :=
  por (pnot (por (literal (call "NOT" [x])) (literal y)))
    (por (pnot (por (literal x) (literal z))) (literal (call "IF" [x, y, z])))

-- clause.theorem-standardize-equal-nil-x
def clauseTheoremStandardizeEqualNilX : Formula :=
  pequal (call "EQUAL" [nil, x]) (call "NOT" [x])

-- clause.theorem-standardize-equal-x-nil
def clauseTheoremStandardizeEqualXNil : Formula :=
  pequal (call "EQUAL" [x, nil]) (call "NOT" [x])

-- clause.theorem-standardize-iff-nil-x
def clauseTheoremStandardizeIffNilX : Formula :=
  pequal (call "IFF" [nil, x]) (call "NOT" [x])

-- clause.theorem-standardize-iff-x-nil
def clauseTheoremStandardizeIffXNil : Formula :=
  pequal (call "IFF" [x, nil]) (call "NOT" [x])

-- definition-of-not
def definitionOfNot : Formula :=
  pequal (call "NOT" [x]) (call "IF" [x, nil, truth])

-- rw.crewrite-rule-lemma
def rwCrewriteRuleLemma : Formula :=
  por (pnot (equation "IFF" x truth)) (pequal (call "NOT" [x]) nil)

-- rw.eqtrace-contradiction-lemma1
def rwEqtraceContradictionLemma1 : Formula :=
  pnot (equation "IFF" nil truth)

-- rw.theorem-equal-of-if-x-y-y
def rwTheoremEqualOfIfXYY : Formula :=
  por (pnot (equation "IFF" x1 x2))
    (por (pnot (por (literal (call "NOT" [x2])) (equation "EQUAL" y w)))
      (por (pnot (por (literal x2) (equation "EQUAL" z w))) (equation "EQUAL" (call "IF" [x1, y, z]) w)))

-- rw.theorem-iff-implies-equal-if-combined
def rwTheoremIffImpliesEqualIfCombined : Formula :=
  por (pnot (equation "IFF" x1 x2))
    (por (pnot (por (literal (call "NOT" [x2])) (equation "EQUAL" y1 y2)))
      (por (pnot (por (literal x2) (equation "EQUAL" z1 z2)))
        (equation "EQUAL" (call "IF" [x1, y1, z1]) (call "IF" [x2, y2, z2]))))

-- rw.theorem-iff-implies-equal-if-specialcase-nil
def rwTheoremIffImpliesEqualIfSpecialcaseNil : Formula :=
  por (pnot (equation "IFF" x1 nil))
    (por (pnot (equation "EQUAL" z1 z2)) (equation "EQUAL" (call "IF" [x1, y1, z1]) z2))

-- rw.theorem-iff-implies-equal-if-specialcase-t
def rwTheoremIffImpliesEqualIfSpecialcaseT : Formula :=
  por (pnot (equation "IFF" x1 x2))
    (por (pequal x2 nil)
      (por (pnot (equation "EQUAL" y1 y2)) (equation "EQUAL" (call "IF" [x1, y1, z1]) y2)))

-- rw.theorem-iff-implies-iff-if-combined
def rwTheoremIffImpliesIffIfCombined : Formula :=
  por (pnot (equation "IFF" x1 x2))
    (por (pnot (por (literal (call "NOT" [x2])) (equation "IFF" y1 y2)))
      (por (pnot (por (literal x2) (equation "IFF" z1 z2)))
        (equation "IFF" (call "IF" [x1, y1, z1]) (call "IF" [x2, y2, z2]))))

-- rw.theorem-iff-implies-iff-if-specialcase-nil
def rwTheoremIffImpliesIffIfSpecialcaseNil : Formula :=
  por (pnot (equation "IFF" x1 nil))
    (por (pnot (equation "IFF" z1 z2)) (equation "IFF" (call "IF" [x1, y1, z1]) z2))

-- rw.theorem-iff-implies-iff-if-specialcase-t
def rwTheoremIffImpliesIffIfSpecialcaseT : Formula :=
  por (pnot (equation "IFF" x1 x2))
    (por (pequal x2 nil)
      (por (pnot (equation "IFF" y1 y2)) (equation "IFF" (call "IF" [x1, y1, z1]) y2)))

-- rw.theorem-iff-of-if-x-y-y
def rwTheoremIffOfIfXYY : Formula :=
  por (pnot (equation "IFF" x1 x2))
    (por (pnot (por (literal (call "NOT" [x2])) (equation "IFF" y w)))
      (por (pnot (por (literal x2) (equation "IFF" z w))) (equation "IFF" (call "IF" [x1, y, z]) w)))

-- theorem-commutativity-of-pequal
def theoremCommutativityOfPequal : Formula :=
  por (pnot (pequal x y)) (pequal y x)

-- theorem-equal-nil-or-t
def theoremEqualNilOrT : Formula :=
  por (pequal (call "EQUAL" [x, y]) nil) (equation "EQUAL" x y)

-- theorem-if-redux-nil
def theoremIfReduxNil : Formula :=
  pequal (call "IF" [nil, y, z]) z

-- theorem-if-when-same
def theoremIfWhenSame : Formula :=
  por (pnot (pequal y z)) (pequal (call "IF" [x, y, z]) y)

-- theorem-iff-from-equal
def theoremIffFromEqual : Formula :=
  por (pnot (equation "EQUAL" x y)) (equation "IFF" x y)

-- theorem-iff-from-pequal
def theoremIffFromPequal : Formula :=
  por (pnot (pequal x y)) (equation "IFF" x y)

-- theorem-iff-nil-or-t
def theoremIffNilOrT : Formula :=
  por (pequal (call "IFF" [x, y]) nil) (equation "IFF" x y)

-- theorem-iff-t-when-nil
def theoremIffTWhenNil : Formula :=
  por (literal x) (pequal (call "IFF" [x, truth]) nil)

-- theorem-iff-t-when-not-nil
def theoremIffTWhenNotNil : Formula :=
  por (pequal x nil) (equation "IFF" x truth)

-- theorem-iff-when-not-nil
def theoremIffWhenNotNil : Formula :=
  por (literal (call "NOT" [x])) (equation "IFF" x truth)

-- theorem-inequality-of-not-x-and-x
def theoremInequalityOfNotXAndX : Formula :=
  pnot (pequal (call "NOT" [x]) x)

-- theorem-not-t-or-not-nil
def theoremNotTOrNotNil : Formula :=
  por (pnot (pequal x truth)) (literal x)

-- theorem-not-when-nil
def theoremNotWhenNil : Formula :=
  por (literal x) (pequal (call "NOT" [x]) truth)

-- theorem-not-when-not-nil
def theoremNotWhenNotNil : Formula :=
  por (pequal x nil) (pequal (call "NOT" [x]) nil)

-- theorem-not-x-and-x-under-iff
def theoremNotXAndXUnderIff : Formula :=
  pequal (call "IFF" [call "NOT" [x], x]) nil

-- theorem-reflexivity-of-equal
def theoremReflexivityOfEqual : Formula :=
  equation "EQUAL" x x

-- theorem-reflexivity-of-iff
def theoremReflexivityOfIff : Formula :=
  equation "IFF" x x

-- theorem-substitute-into-not-pequal
def theoremSubstituteIntoNotPequal : Formula :=
  por (pequal x y) (por (pnot (pequal z x)) (pnot (pequal z y)))

-- theorem-symmetry-of-equal
def theoremSymmetryOfEqual : Formula :=
  pequal (call "EQUAL" [x, y]) (call "EQUAL" [y, x])

-- theorem-symmetry-of-iff
def theoremSymmetryOfIff : Formula :=
  pequal (call "IFF" [x, y]) (call "IFF" [y, x])

-- theorem-transitivity-of-equal
def theoremTransitivityOfEqual : Formula :=
  por (pnot (equation "EQUAL" x y)) (por (pnot (equation "EQUAL" y z)) (equation "EQUAL" x z))

-- theorem-transitivity-of-iff
def theoremTransitivityOfIff : Formula :=
  por (pnot (equation "IFF" x y)) (por (pnot (equation "IFF" y z)) (equation "IFF" x z))

-- theorem-transitivity-of-pequal
def theoremTransitivityOfPequal : Formula :=
  por (pnot (pequal x y)) (por (pnot (pequal y z)) (pequal x z))

def axioms : List Formula :=
  [axiomEqualWhenDiff,
   axiomEqualWhenSame,
   axiomIfWhenNil,
   axiomIfWhenNotNil,
   axiomReflexivity,
   definitionOfNot]

def theorems : List Formula :=
  [clauseCasesLemma,
   clauseTheoremAuxSplitNegative,
   clauseTheoremAuxSplitPositive,
   clauseTheoremStandardizeEqualNilX,
   clauseTheoremStandardizeEqualXNil,
   clauseTheoremStandardizeIffNilX,
   clauseTheoremStandardizeIffXNil,
   rwCrewriteRuleLemma,
   rwEqtraceContradictionLemma1,
   rwTheoremEqualOfIfXYY,
   rwTheoremIffImpliesEqualIfCombined,
   rwTheoremIffImpliesEqualIfSpecialcaseNil,
   rwTheoremIffImpliesEqualIfSpecialcaseT,
   rwTheoremIffImpliesIffIfCombined,
   rwTheoremIffImpliesIffIfSpecialcaseNil,
   rwTheoremIffImpliesIffIfSpecialcaseT,
   rwTheoremIffOfIfXYY,
   theoremCommutativityOfPequal,
   theoremEqualNilOrT,
   theoremIfReduxNil,
   theoremIfWhenSame,
   theoremIffFromEqual,
   theoremIffFromPequal,
   theoremIffNilOrT,
   theoremIffTWhenNil,
   theoremIffTWhenNotNil,
   theoremIffWhenNotNil,
   theoremInequalityOfNotXAndX,
   theoremNotTOrNotNil,
   theoremNotWhenNil,
   theoremNotWhenNotNil,
   theoremNotXAndXUnderIff,
   theoremReflexivityOfEqual,
   theoremReflexivityOfIff,
   theoremSubstituteIntoNotPequal,
   theoremSymmetryOfEqual,
   theoremSymmetryOfIff,
   theoremTransitivityOfEqual,
   theoremTransitivityOfIff,
   theoremTransitivityOfPequal]

/-- The theorem memberships introduced by Level 5. -/
def addedTheorems : List Formula :=
  [rwEqtraceContradictionLemma1,
   rwTheoremEqualOfIfXYY,
   rwTheoremIffImpliesEqualIfCombined,
   rwTheoremIffImpliesEqualIfSpecialcaseNil,
   rwTheoremIffImpliesEqualIfSpecialcaseT,
   rwTheoremIffImpliesIffIfCombined,
   rwTheoremIffImpliesIffIfSpecialcaseNil,
   rwTheoremIffImpliesIffIfSpecialcaseT,
   rwTheoremIffOfIfXYY,
   theoremInequalityOfNotXAndX,
   theoremNotXAndXUnderIff]

end Source

/-- The arity map is represented by its typed cons spine. Lookup preserves the
first binding, including when the source map has repeated keys. -/
def checkContext (ctx : Context) : Bool :=
  ctx.hasArity "NOT" 1 && ctx.hasArity "EQUAL" 2 && ctx.hasArity "IFF" 2 &&
    ctx.hasArity "IF" 3 && Source.axioms.all (fun f => decide (f ∈ ctx.axioms)) &&
    Source.theorems.all (fun f => decide (f ∈ ctx.theorems))

abbrev TermOk (ctx : Context) (t : Term) := t.wellFormed ctx.hasArity (fun _ => true) = true

/-- The membership and first-binding arity conditions of the Level 5 wrapper. -/
structure SourceContext (ctx : Context) : Prop where
  notArity : ctx.hasArity "NOT" 1 = true
  equalArity : ctx.hasArity "EQUAL" 2 = true
  iffArity : ctx.hasArity "IFF" 2 = true
  ifArity : ctx.hasArity "IF" 3 = true
  axioms : ∀ f ∈ Source.axioms, f ∈ ctx.axioms
  theorems : ∀ f ∈ Source.theorems, f ∈ ctx.theorems


end Silmaril.Milawa.Level5
