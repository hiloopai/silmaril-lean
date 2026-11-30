module

import Silmaril.Logic.Milawa.Thms
import Silmaril.ProofFormats.Milawa.Defs
meta import Silmaril.ProofFormats.Milawa.Defs

open Silmaril.Milawa

private def readEvent (text : String) : Except String VerifyEvent :=
  Wire.readObject text >>= Wire.decodeEvent

private def rejected {α : Type} : Except String α → Bool
  | .error _ => true
  | .ok _ => false

private def eqRefl := Formula.pequal (.var "X") (.var "X")
private def axiomAppeal := Appeal.node .axiom eqRefl [] none
private def record : VerifyEvent := ⟨"REFL", eqRefl, axiomAppeal⟩

example : axiomAppeal.check prefixContext = true := by decide

example : (Appeal.node .theorem eqRefl [] none).check prefixContext = false := by decide

example : ((record.apply prefixContext).map
    (fun next => (Appeal.node .theorem eqRefl [] none).check next)) = some true := by decide

example : ({ record with statement := .pnot eqRefl }.apply prefixContext).isNone := by decide

example : (Appeal.node .axiom eqRefl [axiomAppeal] none).check prefixContext = false := by decide

example : (Appeal.node .axiom eqRefl [] (some [])).check prefixContext = false := by decide

example :
    let bad := Appeal.node (.unsupported "INDUCTION") eqRefl [] none
    (Appeal.node .expansion (.por eqRefl eqRefl) [bad] none).check prefixContext = false := by
  decide

example :
    let call := Term.call "CAR" .nil
    (Appeal.node .instantiation (.pequal call call) [axiomAppeal]
      (some [("X", call)])).check prefixContext = false := by decide

private def atom (name : String) := Formula.pequal (.var name) (.var name)

example :
    checkStep prefixContext .cut (.por (atom "Y") (atom "Z"))
      [.por (.pnot (atom "X")) (atom "Z"), .por (atom "X") (atom "Y")] none = false := by decide

#guard match Wire.readObject "(#0=(a . 3) . #0#)" with
  | .ok (.cons a b) => decide (a = .cons (.symbol "A") (.nat 3) ∧ a = b)
  | _ => false

#guard match Wire.readLeadingObject "((if . 3)) #.OTHER-SOURCE" with
  | .ok data => decide (data = .cons (.cons (.symbol "IF") (.nat 3)) .nil)
  | _ => false

#guard ["#2#", "#2=(#2#)", "(#2=(x) #2=(y))", "#2=(#2=(x))", "(a . b c)", "#.X",
  "-1", "1/2", "#(1)", "\"A\"", "#\\Space", "ACL2::X"].all
  (fun text => rejected (Wire.readObject text))

#guard ["(verify x (por* (pnot* (pequal* y y)) (pequal* y y)) (axiom (pequal* y y) . bad))",
  "(verify x (por* (pnot* (pequal* y y)) (pequal* y y)) (axiom (pequal* y y) () () extra))",
  "(verify x (pequal* ((lambda (x) y) z) y) (axiom (pequal* y y)))",
  "(verify x (pequal* x x) (instantiation (pequal* x x) ((axiom (pequal* x x))) ((t . x))))",
  "(verify x (pequal* x x) (axiom (pequal* x x) () bad))",
  "(verify x (pequal* x x) (axiom (pequal* x x) (foo . bar)))"].all
  (fun text => rejected (readEvent text))

#guard ["induction", "skip", "unknown"].all
  (fun method => rejected (readEvent s!"(verify x (pequal* y y) ({method} (pequal* y y)))"))

#guard ["define", "skolem", "switch", "finish", "print", "eval", "unknown"].all
  (fun tag => rejected (readEvent s!"({tag} x)"))

#guard match Wire.readPrefix 2 "((verify first #1=(pequal* x x) (axiom #1#))
  (verify second #1# (theorem #1#)) (define later)" with
  | .ok [first, second] =>
    ((first.apply prefixContext).bind second.apply).isSome &&
      (second.apply prefixContext).isNone
  | _ => false

private def natpArgs : Arguments := .cons (.quote (.nat 0)) .nil
private def natpConclusion : Formula := .pequal (.call "NATP" natpArgs) (.quote (.symbol "T"))
private def natpAppeal : Appeal := .node .baseEval natpConclusion [] none

example : natpAppeal.check prefixContext = false := by decide

example (fallback : Interpretation) : natpConclusion.Valid (baseInterpretation fallback) :=
  Appeal.check_sound (ctx := { prefixContext with baseEval := true }) (appeal := natpAppeal)
    (prefixContext_valid _) (fun _ => baseInterpretation_compatible fallback) (by simp [prefixContext])
    (by decide)

example : ¬ Interpretation.BaseCompatible (fun _ _ => Object.nil) := by
  intro compatible
  have contradiction := baseValue_sound compatible (fun _ => .nil) (name := "NATP")
    (args := natpArgs) (value := .symbol "T") (by decide)
  simp [Term.eval, Object.nil] at contradiction

private def unary (term : Term) : Arguments := .cons term .nil

private def identityLambda (actual : Term) : Term := .lambdaApp ["X"] (.var "X") (unary actual)

private def shadowingLambda : Term :=
  .lambdaApp ["X"] (identityLambda (.var "X")) (unary (.var "Y"))

/-- The replacement `Y` stays in the actual arguments. The inner formal binds its own body. -/
example (interpret : Interpretation) (env : Valuation) :
    shadowingLambda.eval interpret env = (identityLambda (.var "Y")).eval interpret env :=
  Term.eval_beta interpret env (by decide)

example (interpret : Interpretation) (env : Valuation) :
    shadowingLambda.eval interpret env = env "Y" := by
  simp [shadowingLambda, identityLambda, unary, Term.eval, Term.evalArgs, bindValues]

example :
    (Appeal.node .betaReduction (.pequal shadowingLambda (identityLambda (.var "Y"))) [] none).check
      prefixContext = true := by decide

example :
    let openBody := Term.lambdaApp ["X"] (.var "Y") (unary (.var "Z"))
    (Appeal.node .betaReduction (.pequal openBody (.var "Y")) [] none).check prefixContext = false := by
  decide

example :
    let badActual := Term.call "CAR" .nil
    let lhs := Term.lambdaApp ["X"] (.quote .nil) (unary badActual)
    (Appeal.node .betaReduction (.pequal lhs (.quote .nil)) [] none).check prefixContext = false := by
  decide

example : prefixContext.induction = false := rfl

/-- An identity substitution in an active case cannot discharge its decrease in a
source-compatible model. This includes contexts that could supply the formula syntactically. -/
example {interpret : Interpretation} (compatible : interpret.OrdinalCompatible)
    (data : InductionData) (branch : InductionBranch) (env : Valuation)
    (ordinal : data.ordinal.holds interpret env) (active : branch.condition.holds interpret env)
    (decrease : (branch.decrease data.measure []).holds interpret env) : False := by
  let rank : interpret.OrdinalValues := ⟨data.measure.eval interpret env, ordinal⟩
  apply compatible.wellFounded.irrefl.irrefl rank
  change interpret "ORD<" [data.measure.eval interpret env, data.measure.eval interpret env] = .symbol "T"
  have less := Or.resolve_left decrease (fun inactive => inactive active)
  change interpret "ORD<" [(data.measure.substitute []).eval interpret env,
    data.measure.eval interpret env] = .symbol "T" at less
  rw [Term.eval_substitute] at less
  exact less

#print axioms lambdaBinderValid_iff
#print axioms Term.eval_substitute
#print axioms Term.eval_beta
#print axioms BaseFunction.eval_isSome_iff
#print axioms baseInterpretation_compatible
#print axioms baseValue_isSome_iff
#print axioms baseValue_sound
#print axioms Formula.functionalEquality_valid
#print axioms Object.ordp_eq_ordinalEncoding
#print axioms Object.ordLess_eq_ordinalEncoding
#print axioms ordinalInterpretation_compatible
#print axioms ordinalInterpretation_preservesBase
#print axioms Interpretation.OrdinalCompatible.wellFounded
#print axioms InductionData.valid_of_obligations
#print axioms Appeal.check_sound
#print axioms VerifyEvent.apply_sound
#print axioms prefixContext_valid
