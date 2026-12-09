module

public import Silmaril.Logic.Milawa.Level4.CaseSplit.Defs

/-! The context checks in the pinned ACL2 8.7 `level4.proofp` wrapper.
The appeal recognizer and recursive proof check belong to the checker. -/

@[expose] public section

namespace Silmaril.Milawa.Level4.Wrapper

open Formula (pequal pnot por)

local notation "x" => Term.var "X"
local notation "y" => Term.var "Y"
local notation "z" => Term.var "Z"
local notation "nil" => Term.quote Object.nil
local notation "t" => Term.quote Object.truth
local notation "notTerm" => (fun a => Term.call "NOT" (Arguments.cons a Arguments.nil))
local notation "equalTerm" => (fun a b => Term.call "EQUAL" (Arguments.cons a (Arguments.cons b Arguments.nil)))
local notation "iffTerm" => (fun a b => Term.call "IFF" (Arguments.cons a (Arguments.cons b Arguments.nil)))
local notation "ifTerm" => (fun a b c => Term.call "IF" (Arguments.cons a (Arguments.cons b (Arguments.cons c Arguments.nil))))
local notation "ne" => (fun a b => pnot (pequal a b))

/-- The `clause.theorem-aux-split-positive` entry in the source theorem table. -/
def positiveSplitTheorem : Formula :=
  por (pnot (por (ne (notTerm x) nil) (ne y nil)))
    (por (pnot (por (ne x nil) (ne z nil))) (ne (ifTerm x y z) nil))

/-- The `clause.theorem-aux-split-negative` entry in the source theorem table. -/
def negativeSplitTheorem : Formula :=
  por (pnot (por (ne (notTerm x) nil) (ne (notTerm y) nil)))
    (por (pnot (por (ne x nil) (ne (notTerm z) nil))) (ne (notTerm (ifTerm x y z)) nil))

/-- The `rw.crewrite-rule-lemma` entry in the source theorem table. -/
def rewriteTraceTheorem : Formula :=
  por (ne (iffTerm x t) t) (pequal (notTerm x) nil)

/-- The axiom membership added by Level 4. -/
def addedAxioms : List Formula := [pequal (notTerm x) (ifTerm x nil t)] -- definition-of-not

/-- The theorem memberships added by Level 4. -/
def addedTheorems : List Formula :=
  [ CaseSplit.casesTheorem
  , negativeSplitTheorem
  , positiveSplitTheorem
  , pequal (equalTerm nil x) (notTerm x)                    -- clause.theorem-standardize-equal-nil-x
  , pequal (equalTerm x nil) (notTerm x)                    -- clause.theorem-standardize-equal-x-nil
  , pequal (iffTerm nil x) (notTerm x)                      -- clause.theorem-standardize-iff-nil-x
  , pequal (iffTerm x nil) (notTerm x)                      -- clause.theorem-standardize-iff-x-nil
  , rewriteTraceTheorem
  , pequal (ifTerm nil y z) z                               -- theorem-if-redux-nil
  , por (ne y z) (pequal (ifTerm x y z) y) ]                -- theorem-if-when-same

/-- Distinct axiom memberships in the transitive `@obligations level4.step-okp`. -/
def requiredAxioms : List Formula :=
  [ por (pequal x y) (pequal (equalTerm x y) nil)            -- axiom-equal-when-diff
  , por (ne x y) (pequal (equalTerm x y) t)                  -- axiom-equal-when-same
  , por (ne x nil) (pequal (ifTerm x y z) z)                 -- axiom-if-when-nil
  , por (pequal x nil) (pequal (ifTerm x y z) y)             -- axiom-if-when-not-nil
  , pequal x x ] ++ addedAxioms                            -- axiom-reflexivity

/-- The source theorem used to substitute into a negated equality. -/
def substituteIntoNotPequalTheorem : Formula := por (pequal x y) (por (ne z x) (ne z y))

/-- Distinct theorem memberships in the transitive `@obligations level4.step-okp`. -/
def requiredTheorems : List Formula :=
  [ por (ne x y) (pequal y x)                               -- theorem-commutativity-of-pequal
  , por (pequal (equalTerm x y) nil) (pequal (equalTerm x y) t) -- theorem-equal-nil-or-t
  , por (ne (equalTerm x y) t) (pequal (iffTerm x y) t)      -- theorem-iff-from-equal
  , por (ne x y) (pequal (iffTerm x y) t)                    -- theorem-iff-from-pequal
  , por (pequal (iffTerm x y) nil) (pequal (iffTerm x y) t)  -- theorem-iff-nil-or-t
  , por (ne x nil) (pequal (iffTerm x t) nil)                -- theorem-iff-t-when-nil
  , por (pequal x nil) (pequal (iffTerm x t) t)              -- theorem-iff-t-when-not-nil
  , por (ne (notTerm x) nil) (pequal (iffTerm x t) t)        -- theorem-iff-when-not-nil
  , por (ne x t) (ne x nil)                                 -- theorem-not-t-or-not-nil
  , por (ne x nil) (pequal (notTerm x) t)                    -- theorem-not-when-nil
  , por (pequal x nil) (pequal (notTerm x) nil)              -- theorem-not-when-not-nil
  , pequal (equalTerm x x) t                                -- theorem-reflexivity-of-equal
  , pequal (iffTerm x x) t                                  -- theorem-reflexivity-of-iff
  , substituteIntoNotPequalTheorem
  , pequal (equalTerm x y) (equalTerm y x)                   -- theorem-symmetry-of-equal
  , pequal (iffTerm x y) (iffTerm y x)                       -- theorem-symmetry-of-iff
  , por (ne (equalTerm x y) t) (por (ne (equalTerm y z) t) (pequal (equalTerm x z) t))
  -- theorem-transitivity-of-iff
  , por (ne (iffTerm x y) t) (por (ne (iffTerm y z) t) (pequal (iffTerm x z) t))
  , por (ne x y) (por (ne y z) (pequal x z)) ] ++ addedTheorems -- theorem-transitivity-of-pequal

/-- All context facts checked by `level4.proofp` before checking the tree.
The context's arity lookup uses the first binding. -/
structure Facts (ctx : Context) : Prop where
  axioms : ∀ f ∈ requiredAxioms, f ∈ ctx.axioms
  theorems : ∀ f ∈ requiredTheorems, f ∈ ctx.theorems
  notArity : ctx.hasArity "NOT" 1 = true
  equalArity : ctx.hasArity "EQUAL" 2 = true
  iffArity : ctx.hasArity "IFF" 2 = true
  ifArity : ctx.hasArity "IF" 3 = true

def check (ctx : Context) : Bool :=
  requiredAxioms.all (fun f => decide (f ∈ ctx.axioms)) &&
  requiredTheorems.all (fun f => decide (f ∈ ctx.theorems)) &&
  ctx.hasArity "NOT" 1 && ctx.hasArity "EQUAL" 2 && ctx.hasArity "IFF" 2 &&
  ctx.hasArity "IF" 3

end Silmaril.Milawa.Level4.Wrapper

namespace Silmaril.Milawa.Level4

abbrev SourceContext := Wrapper.Facts
abbrev checkContext := Wrapper.check

end Silmaril.Milawa.Level4
