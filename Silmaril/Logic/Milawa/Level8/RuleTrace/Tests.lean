module

import Silmaril.Logic.Milawa.Level8.RuleTrace.Thms
import all Silmaril.Logic.Milawa.Level8.Inference.Defs

open Silmaril.Milawa
open Silmaril.Milawa.Level8 (Hypbox binary)
open Silmaril.Milawa.Level8.RuleTrace

private def x : Term := .var "X"
private def y : Term := .var "Y"
private def a : Term := .quote (.nat 7)
private def b : Term := .quote (.nat 9)
private def unary (name : String) (term : Term) : Term := .call name (.cons term .nil)

private def rule (equiv : String) : Rule :=
  ⟨"DEMO", "REWRITE", [], equiv, binary "F" x x, unary "G" y,
    [.call "SYNTAX-ONLY" .nil], []⟩

private def instanceOf (equiv : String) (mode : Bool) (box : Hypbox) : Application :=
  ⟨⟨box, binary "F" a a, unary "G" b, mode⟩, rule equiv,
    [("Y", b), ("X", a), ("X", b), ("Y", a)]⟩

private def contextOf (app : Application) : Context :=
  { arities := [("F", 2), ("G", 1), ("EQUAL", 2), ("IFF", 2)]
    theorems := [app.rule.formula, truthCases false, truthCases true, iffFromEqual] }

private def checks (app : Application) : Bool :=
  let ctx := contextOf app
  app.unconditionalGuard ctx && app.outputGuard ctx &&
    (Level1.level.check ctx app.compileUnconditional == some app.target.formula)

private def boxed : Hypbox := ⟨[.var "LEFT"], [.var "RIGHT"]⟩
private def equalApp : Application := instanceOf "EQUAL" false boxed
private def liftApp : Application := instanceOf "EQUAL" true boxed

example : checks (instanceOf "EQUAL" false ⟨[], []⟩) = true := by decide
example : checks equalApp = true := by decide
example : checks liftApp = true := by decide
example : checks (instanceOf "IFF" true ⟨[], []⟩) = true := by decide
example : checks (instanceOf "IFF" true boxed) = true := by decide
example : (instanceOf "IFF" false boxed).fieldsOk = false := by decide
example : (instanceOf "CUSTOM" true boxed).fieldsOk = false := by decide

example : Level1.level.Accepts (contextOf liftApp) liftApp.compileUnconditional liftApp.target.formula :=
  liftApp.unconditional_accepted (by decide) ((liftApp.outputGuard_iff _).mp (by decide))

private def equalOnly : Context :=
  { arities := [("F", 2), ("G", 1), ("EQUAL", 2)]
    theorems := [equalApp.rule.formula, truthCases false] }

example : Level1.level.Accepts equalOnly equalApp.compileUnconditional equalApp.target.formula :=
  equalApp.unconditional_accepted (by decide) ((equalApp.outputGuard_iff _).mp (by decide))

example : patmatch [] (binary "F" x y) (binary "F" a b) = some [("Y", b), ("X", a)] := by decide
example : patmatch [] (binary "F" x x) (binary "F" a b) = none := by decide
example : patmatch [] (binary "F" x y) (unary "F" a) = none := by decide
example : patternMatches x x [] = false := by decide
example : patternMatches x x [("X", x)] = true := by decide
example : patternMatches a b [] = false := by decide
example : submap [("X", a), ("X", b)] [("X", a)] = true := by decide
example : submap [("X", a)] [("X", b), ("X", a)] = false := by decide

private def lambdaTerm : Term := .lambda ["L"] (.var "L") (.cons a .nil)
example : patternMatches lambdaTerm lambdaTerm [] = false := by decide
example : patternMatches x lambdaTerm [("X", lambdaTerm)] = true := by decide

example : ({equalApp with sigma := [("X", b), ("X", a), ("Y", b)]}).fieldsOk = false := by decide
example : ({equalApp with sigma := [("X", a), ("Y", a), ("Y", b)]}).fieldsOk = false := by decide

private def shadowedInvalidArity : Application :=
  {equalApp with sigma := equalApp.sigma ++ [("X", .call "UNREGISTERED" .nil)]}

example : shadowedInvalidArity.fieldsOk = true := by decide
example : shadowedInvalidArity.environmentOk (contextOf shadowedInvalidArity) = false := by decide

private def conditionalRuleInLeaf : Application :=
  {equalApp with rule := {equalApp.rule with hyps := [⟨x, .never, false, 0⟩]}}

example : conditionalRuleInLeaf.sourceGuard (contextOf conditionalRuleInLeaf) = true := by decide
example : conditionalRuleInLeaf.unconditionalGuard (contextOf conditionalRuleInLeaf) = false := by decide

private def axiomOnly : Context :=
  {contextOf equalApp with axioms := [equalApp.rule.formula], theorems := [truthCases false]}

example : equalApp.environmentOk axiomOnly = false := by decide

private def noConversion : Context :=
  {contextOf liftApp with theorems := [liftApp.rule.formula, truthCases false]}

example : liftApp.unconditionalGuard noConversion = true := by decide
example : liftApp.outputGuard noConversion = false := by decide

#print axioms submap_iff
#print axioms patmatch_iff
#print axioms patternMatches_iff
#print axioms PatternInstance.substitute_eq
#print axioms Application.fieldsOk_iff
#print axioms Application.environmentOk_iff
#print axioms Application.sourceGuard_iff
#print axioms Application.unconditionalGuard_iff
#print axioms Application.outputGuard_iff
#print axioms Application.instantiatedClause_eq
#print axioms Application.instance_accepted
#print axioms Application.finish_accepted
#print axioms Application.unconditional_accepted
