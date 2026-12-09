module

public import Silmaril.Logic.Milawa.Level11.Checked.Prop

/-! Exact source table entries used by the formula and literal bridges. -/

@[expose] public section

namespace Silmaril.Milawa.Level11

def nilTerm : Term := .quote .nil
def trueTerm : Term := .quote .truth
def call2 (fn : String) (a b : Term) : Term := .call fn (.cons a (.cons b .nil))
def ifTerm (a b c : Term) : Term := .call "IF" (.cons a (.cons b (.cons c .nil)))

/-- The source `logic.compile-formula` produces a Boolean term using only EQUAL and IF. -/
def compileFormula : Formula → Term
  | .pequal lhs rhs => call2 "EQUAL" lhs rhs
  | .pnot f => ifTerm (compileFormula f) nilTerm trueTerm
  | .por f g => ifTerm (compileFormula f) trueTerm (compileFormula g)

namespace Bridge

inductive Source where
  | reflexivity | equalWhenSame | equalWhenDiff | ifWhenNil | ifWhenNotNil
  | ifWhenSame | pequalCommutes | pequalTransitive | notTrueOrNotNil
  | notWhenNil | notWhenNotNil | definitionOfNot
  | standardizeEqualLeft | standardizeEqualRight | standardizeIffLeft | standardizeIffRight
  deriving DecidableEq

def Source.method : Source → Level1.Method
  | .reflexivity | .equalWhenSame | .equalWhenDiff | .ifWhenNil | .ifWhenNotNil
  | .definitionOfNot => .axiom
  | _ => .theorem

local infix:60 " =ᶠ " => Formula.pequal
local prefix:75 "¬ᶠ" => Formula.pnot
local infixr:55 " ∨ᶠ " => Formula.por

/-- These are the pinned theorem and axiom statements, using source variables. -/
def Source.formula (source : Source) : Formula :=
  let x := Term.var "X"
  let y := Term.var "Y"
  let z := Term.var "Z"
  let n := nilTerm
  let t := trueTerm
  let neg := unary "NOT" x
  match source with
  | .reflexivity => x =ᶠ x
  | .equalWhenSame => ¬ᶠ(x =ᶠ y) ∨ᶠ (call2 "EQUAL" x y =ᶠ t)
  | .equalWhenDiff => (x =ᶠ y) ∨ᶠ (call2 "EQUAL" x y =ᶠ n)
  | .ifWhenNil => literal x ∨ᶠ (ifTerm x y z =ᶠ z)
  | .ifWhenNotNil => (x =ᶠ n) ∨ᶠ (ifTerm x y z =ᶠ y)
  | .ifWhenSame => ¬ᶠ(y =ᶠ z) ∨ᶠ (ifTerm x y z =ᶠ y)
  | .pequalCommutes => ¬ᶠ(x =ᶠ y) ∨ᶠ (y =ᶠ x)
  | .pequalTransitive => ¬ᶠ(x =ᶠ y) ∨ᶠ ¬ᶠ(y =ᶠ z) ∨ᶠ (x =ᶠ z)
  | .notTrueOrNotNil => ¬ᶠ(x =ᶠ t) ∨ᶠ literal x
  | .notWhenNil => literal x ∨ᶠ (neg =ᶠ t)
  | .notWhenNotNil => (x =ᶠ n) ∨ᶠ (neg =ᶠ n)
  | .definitionOfNot => neg =ᶠ ifTerm x n t
  | .standardizeEqualLeft => call2 "EQUAL" n x =ᶠ neg
  | .standardizeEqualRight => call2 "EQUAL" x n =ᶠ neg
  | .standardizeIffLeft => call2 "IFF" n x =ᶠ neg
  | .standardizeIffRight => call2 "IFF" x n =ᶠ neg

def Source.ok (ctx : Context) (source : Source) : Bool :=
  Level1.step ctx source.method source.formula [] .none

def formulaSources : List Source :=
  [.equalWhenSame, .equalWhenDiff, .ifWhenNil, .ifWhenNotNil, .ifWhenSame,
    .pequalCommutes, .pequalTransitive, .notTrueOrNotNil]

def useSources : List Source :=
  formulaSources ++ [.notWhenNotNil]

def formulaEnvOk (ctx : Context) : Bool :=
  ctx.hasArity "IF" 3 && ctx.hasArity "EQUAL" 2 && formulaSources.all (Source.ok ctx)

def cleanupSources : List Source :=
  [.reflexivity, .equalWhenSame, .pequalCommutes, .pequalTransitive, .notTrueOrNotNil,
    .notWhenNil, .notWhenNotNil, .definitionOfNot, .standardizeEqualLeft,
    .standardizeEqualRight, .standardizeIffLeft, .standardizeIffRight]

def useEnvOk (ctx : Context) : Bool :=
  ctx.hasArity "IF" 3 && ctx.hasArity "EQUAL" 2 && ctx.hasArity "NOT" 1 &&
    useSources.all (Source.ok ctx)

def cleanupEnvOk (ctx : Context) : Bool :=
  ctx.hasArity "IF" 3 && ctx.hasArity "EQUAL" 2 && ctx.hasArity "NOT" 1 &&
    ctx.hasArity "IFF" 2 && cleanupSources.all (Source.ok ctx)

/-- The context used by the pinned formula compiler. Both compiler conclusions
use only IF, EQUAL and the checked entries in `formulaSources`. -/
structure FormulaEnv (ctx : Context) : Prop where
  ifArity : ctx.hasArity "IF" 3 = true
  equalArity : ctx.hasArity "EQUAL" 2 = true
  sourceOk : ∀ source ∈ formulaSources, source.ok ctx = true

theorem formulaEnv_of_ok {ctx : Context} (ok : formulaEnvOk ctx = true) : FormulaEnv ctx := by
  simp only [formulaEnvOk, Bool.and_eq_true_iff, List.all_eq_true] at ok
  exact ⟨ok.1.1, ok.1.2, ok.2⟩

structure Arities (ctx : Context) : Prop where
  ifArity : ctx.hasArity "IF" 3 = true
  equalArity : ctx.hasArity "EQUAL" 2 = true
  notArity : ctx.hasArity "NOT" 1 = true

structure UseEnv (ctx : Context) : Prop extends Arities ctx where
  sourceOk : ∀ source ∈ useSources, source.ok ctx = true

theorem UseEnv.formulaEnv {ctx : Context} (env : UseEnv ctx) : FormulaEnv ctx :=
  ⟨env.ifArity, env.equalArity, fun source member => env.sourceOk source
    (List.mem_append_left _ member)⟩

structure CleanupEnv (ctx : Context) : Prop extends Arities ctx where
  iffArity : ctx.hasArity "IFF" 2 = true
  sourceOk : ∀ source ∈ cleanupSources, source.ok ctx = true

theorem useEnv_of_ok {ctx : Context} (ok : useEnvOk ctx = true) : UseEnv ctx := by
  simp only [useEnvOk, Bool.and_eq_true_iff, List.all_eq_true] at ok
  exact ⟨⟨ok.1.1.1, ok.1.1.2, ok.1.2⟩, ok.2⟩

theorem cleanupEnv_of_ok {ctx : Context} (ok : cleanupEnvOk ctx = true) : CleanupEnv ctx := by
  simp only [cleanupEnvOk, Bool.and_eq_true_iff, List.all_eq_true] at ok
  exact ⟨⟨ok.1.1.1.1, ok.1.1.1.2, ok.1.1.2⟩, ok.1.2, ok.2⟩

variable {ctx : Context}

def n : ArityTerm ctx := .quote ctx .nil
def t : ArityTerm ctx := .quote ctx .truth

def eqTerm (env : Arities ctx) (a b : ArityTerm ctx) : ArityTerm ctx :=
  .call2 "EQUAL" rfl env.equalArity a b

def iteTerm (env : Arities ctx) (a b c : ArityTerm ctx) : ArityTerm ctx :=
  .call3 "IF" rfl env.ifArity a b c

def notTerm (env : Arities ctx) (a : ArityTerm ctx) : ArityTerm ctx :=
  .call1 "NOT" rfl env.notArity a

theorem boundTermSyntax (term : ArityTerm ctx) : term.val.syntaxOk = true :=
  termSyntax_of_arity term.property

def Source.instanceProof (source : Source) (ok : source.ok ctx = true) (sigma : Substitution)
    (sigmaOk : substitutionOk sigma = true) (target : ArityFormula ctx)
    (exactClaim : source.formula.substitute sigma = target.val) : Proof target := by
  let leaf := CheckedAppeal.leaf source.method source.formula ok
  apply leaf.unary .instantiation _ (.substitution sigma)
  simp [Level1.step, formulaSyntax_of_arity target.property, target.property, sigmaOk, exactClaim]

def Source.inst1 (source : Source) (ok : source.ok ctx = true) (x : ArityTerm ctx)
    (target : ArityFormula ctx)
    (exactClaim : source.formula.substitute [("X", x.val)] = target.val) : Proof target :=
  source.instanceProof ok [("X", x.val)] (by simp [substitutionOk, boundTermSyntax x, variableName])
    target exactClaim

def Source.inst2 (source : Source) (ok : source.ok ctx = true) (x y : ArityTerm ctx)
    (target : ArityFormula ctx)
    (exactClaim : source.formula.substitute [("X", x.val), ("Y", y.val)] = target.val) :
    Proof target :=
  source.instanceProof ok [("X", x.val), ("Y", y.val)]
    (by simp [substitutionOk, boundTermSyntax x, boundTermSyntax y, variableName]) target exactClaim

def Source.inst3 (source : Source) (ok : source.ok ctx = true) (x y z : ArityTerm ctx)
    (target : ArityFormula ctx)
    (exactClaim : source.formula.substitute
      [("X", x.val), ("Y", y.val), ("Z", z.val)] = target.val) : Proof target :=
  source.instanceProof ok [("X", x.val), ("Y", y.val), ("Z", z.val)]
    (by simp [substitutionOk, boundTermSyntax x, boundTermSyntax y, boundTermSyntax z, variableName]) target exactClaim

end Bridge
end Silmaril.Milawa.Level11
