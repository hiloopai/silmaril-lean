module

import Silmaril.Logic.Milawa.ClauseRewrite.Live.Syntax.Thms
import Silmaril.Logic.Milawa.ClauseRewrite.Live.Thms
import Silmaril.Logic.Milawa.Level9.Live.Thms
import Silmaril.Logic.Milawa.Level10.Live.Thms
import Silmaril.Logic.Milawa.Level8.Wrapper.Thms

meta import Silmaril.Logic.Milawa.Level9.Live.Defs
meta import Silmaril.Logic.Milawa.Level10.Live.Defs
meta import Silmaril.Logic.Milawa.Level8.Wrapper.Defs

namespace Silmaril.Milawa.LiveSyntaxTests

open Level8
open ClauseRewrite.Live
open Level1 (Appeal)

private def a : Term := .var "A"
private def b : Term := .var "B"
private def x : Term := .var "X"
private def y : Term := .var "Y"
private def z : Term := .var "Z"
private def sym (name : String) : Term := .quote (.symbol name)
private def nat (value : Nat) : Term := .quote (.nat value)
private def unary (name : String) (arg : Term) : Term := .call name (.cons arg .nil)
private def nullary (name : String) : Term := .call name .nil
private def missing := nullary "MISSING"
private def overflow := binary "+" (nat 1073741823) (nat 1)
private def malformed := unary "EQUAL" truthTerm
private def test (depth : Nat) (term : Term) := Syntax.evaluate [] depth term

-- The restriction sees a quoted source term even when the match itself
-- is a constant. Extension preserves repeated free variables and map order.
private def sigma : Substitution := [("X", a), ("Y", truthTerm), ("X", b)]
private def quoted : Substitution := [("X", sym "A"), ("Y", .quote (EqTrace.termObject truthTerm)), ("X", sym "B")]
#guard Syntax.quoteRange sigma == quoted
#guard (Syntax.quoteRange sigma).lookup "X" == some (sym "A")
private def boundBody := Term.lambda ["B"] b (.cons z .nil)
private def repeated := binary "G" (binary "G" z y) boundBody
#guard Syntax.termVars repeated == ["Z", "Y", "Z"]
#guard Syntax.extendGroundingSigma repeated quoted == [("Z", sym "Z"), ("Z", sym "Z")] ++ quoted
#guard repeated.substitute (Syntax.extendGroundingSigma repeated quoted) ==
  binary "G" (binary "G" (sym "Z") (.quote (EqTrace.termObject truthTerm)))
    (.lambda ["B"] b (.cons (sym "Z") .nil))
#guard Syntax.checkRestrictions [] 1 quoted [binary "EQUAL" z (sym "Z")] == some .passed
#guard Syntax.checkRestrictions [] 1 quoted [unary "LOGIC.CONSTANTP" y] == some .passed
#guard Syntax.checkRestrictions [] 1 quoted [unary "LOGIC.CONSTANTP" x] == some .falseValue

#guard test 0 truthTerm == some none
#guard test 1 nilTerm == some (some .nil)
#guard test 1 missing == some none
#guard test 1 x == some none
#guard test 1 malformed == some none
#guard test 1 (ifTerm truthTerm (nat 7) overflow) == some (some (.nat 7))
#guard test 1 (ifTerm nilTerm overflow (nat 8)) == some (some (.nat 8))
#guard test 1 (ifTerm missing overflow overflow) == some none
#guard test 1 (binary "CONS" missing overflow) == none
#guard test 1 (binary "CONS" overflow missing) == none
#guard test 1 (binary "+" (nat 1073741822) (nat 1)) == some (some (.nat 1073741823))
#guard test 1 (binary "-" (sym "X") (nat 1)) == some (some (.nat 0))
#guard test 1 (unary "CAR" (nat 2)) == some (some .nil)
#guard test 1 (binary "SYMBOL-<" (nat 1) (sym "O")) == some (some .truth)
#guard test 1 (binary "LOGIC.TERM-<" (.quote (EqTrace.termObject (unary "F" truthTerm))) (sym "A")) ==
  some (some .truth)
#guard test 1 (binary "LOGIC.TERM-<" (.quote (EqTrace.termObject (nat 1073741824))) (sym "A")) == none
#guard Syntax.checkRestrictions [] 1 [] [nilTerm, overflow] == some .falseValue
#guard Syntax.checkRestrictions [] 1 [] [missing, overflow] == some .evaluationFailed
#guard Syntax.checkRestrictions [] 1 [] [overflow, nilTerm] == none
#guard Syntax.checkRestrictions [] 1 [] [truthTerm, overflow] == none
#guard Syntax.checkRestrictions [] 0 [] [] == some .passed

private def allow : Definition := ⟨"GATE", ["X"], x⟩
private def deny : Definition := ⟨"GATE", ["X"], nilTerm⟩
private def wrongArity : Definition := ⟨"GATE", [], truthTerm⟩
private def nested : Definition := ⟨"NESTED", ["X"], unary "GATE" x⟩
private def callGate := unary "GATE" (nat 7)
#guard Syntax.evaluate [allow, deny] 1 callGate == some none
#guard Syntax.evaluate [allow, deny] 2 callGate == some (some (.nat 7))
#guard Syntax.evaluate [deny, allow] 2 callGate == some (some .nil)
#guard Syntax.evaluate [wrongArity, allow] 2 callGate == some none
#guard Syntax.evaluate [allow, wrongArity] 2 (nullary "GATE") == some none
#guard Syntax.evaluate [nested, allow] 2 (unary "NESTED" (nat 7)) == some none
#guard Syntax.evaluate [nested, allow] 3 (unary "NESTED" (nat 7)) == some (some (.nat 7))
#guard Syntax.evaluate [⟨"EQUAL", ["X"], x⟩] 2 malformed == some none
#guard Syntax.evaluate [⟨"EQUAL", ["X", "Y"], truthTerm⟩] 2 (binary "EQUAL" a b) == some none
#guard Syntax.evaluate [⟨"EQUAL", ["X", "Y"], truthTerm⟩] 2 (binary "EQUAL" (nat 4) (nat 5)) ==
  some (some .nil)
private def lambda := Term.lambda ["Y"] (ifTerm y callGate overflow) (.cons truthTerm .nil)
#guard Syntax.evaluate [allow] 2 lambda == some none
#guard Syntax.evaluate [allow] 3 lambda == some (some (.nat 7))

private def box : Hypbox := ⟨[], []⟩
private def assms : Assumptions := ⟨box, {}⟩
private def target := unary "F" a
private def mkRule (name : String) (restrictions : List Term) : Rule :=
  ⟨name, "OUTSIDE", [], "IFF", unary "F" x, x, restrictions, []⟩
private def reject := mkRule "FALSE" [nilTerm, overflow]
private def fail := mkRule "UNEVALUABLE" [missing, overflow]
private def accept := mkRule "TRUE" [unary "GATE" x, binary "EQUAL" z (sym "Z")]
private def invalid := mkRule "ERROR" [overflow]
private def sourceRules := [reject, fail, accept, invalid]
private def sourceWorld : World :=
  { index := 4, depth := 2, urwn := 1, noexec := ["GATE"], defs := [allow]
    theories := [("DEFAULT", .node "F" .empty .empty [("OUTSIDE", sourceRules)])] }
private def base : Context :=
  { arities := [("EQUAL", 2), ("IFF", 2), ("NOT", 1), ("IF", 3), ("GATE", 1), ("F", 1)]
    axioms := literal a :: allow.equation :: Level8.Wrapper.Source.axiomGates
    theorems := sourceRules.map Rule.formula ++ Level8.Wrapper.Source.theoremGates }
private def ctrl := Control.fromWorld base sourceWorld "DEFAULT"
private def originalSigma : Substitution := [("X", a)]
private def directUnconditional := Trace.unconditionalRule (application box target true accept originalSigma)
private def applied : Trace := .conditionalRule (application box target true accept originalSigma) []
private def goal := literal target
private def child := Appeal.node .axiom (literal a) [] .none
private def stepWith (trace : Trace) : CcStep := ⟨target, box, .rewrite trace⟩
private def planWith (trace : Trace) : Level10.Live.Plan :=
  ⟨⟨[target], [a], "DEFAULT", []⟩, [stepWith trace].mapM StepRecord.ofStep⟩
private def computed9 := Level9.Live.compute base [sourceWorld] 4 "DEFAULT" [target]

#guard World.valid base sourceWorld
#guard ctrl.ruleSyntax reject originalSigma == some .falseValue
#guard ctrl.ruleSyntax fail originalSigma == some .evaluationFailed
#guard ctrl.ruleSyntax accept originalSigma == some .passed
#guard ctrl.ruleSyntax invalid originalSigma == none
#guard ((tryUnconditional ctrl target true sourceRules).join.map TraceRecord.encode) ==
  some (TraceRecord.encode directUnconditional)
#guard (tryUnconditional ctrl target true [invalid, accept]).isNone
#guard (tryUnconditional ctrl target true [reject, fail]).any Option.isNone
#guard (tryRules ctrl assms 0 0 [] target true [reject, fail] {}).any
  (fun result => result.value.isNone && !result.limited && result.cache.entries.isEmpty)
#guard (computed9.map (fun computed => computed.traces.map TraceRecord.encode)) ==
  some [TraceRecord.encode (transTrace directUnconditional (failTrace box a true))]
#guard Level9.Live.claimsGuard base [sourceWorld] 4 "DEFAULT" [target] [a] goal [literal a]
#guard (computed9.bind fun computed => computed.build base [a] child).any
  (fun proof => proof.claim == goal && proof.checkTree base)
#guard Level10.Live.claimsGuard base [sourceWorld] 4 (planWith applied) goal [literal a]
#guard (Level10.Live.build base [sourceWorld] 4 (planWith applied) goal [child]).any
  (fun proof => proof.claim == goal && proof.checkTree base)

private def stepWithSigma (candidate : Substitution) : Trace :=
  let app := application box target true accept originalSigma
  .conditionalRule { app with sigma := candidate } []

#guard !(Level10.Live.claimsGuard base [sourceWorld] 4
  (planWith (stepWithSigma (Syntax.quoteRange originalSigma))) goal [literal a])
#guard !(Level10.Live.claimsGuard base [sourceWorld] 4
  (planWith (stepWithSigma (("Z", sym "Z") :: originalSigma))) goal [literal a])

private def shadeContext : Context :=
  { base with definitions := [deny, allow], axioms := deny.equation :: base.axioms }
private def shadowWorld : World := { sourceWorld with defs := [allow, deny] }
private def reversedWorld : World := { sourceWorld with defs := [deny, allow] }
#guard Level9.Live.claimsGuard shadeContext [shadowWorld] 4 "DEFAULT" [target] [a] goal [literal a]
#guard Level10.Live.claimsGuard shadeContext [shadowWorld] 4 (planWith applied) goal [literal a]
#guard (Level9.Live.compute shadeContext [reversedWorld] 4 "DEFAULT" [target]).isNone
#guard (Level10.Live.compute shadeContext [reversedWorld] 4 (planWith applied)).isNone
#guard (Level9.Live.compute base [{ sourceWorld with depth := 1, urwn := 20 }] 4 "DEFAULT" [target]).isNone
#guard (Level10.Live.compute base [{ sourceWorld with depth := 1, rlimit := 20 }] 4 (planWith applied)).isNone

-- The first critical-hypothesis extension binds Z to B. Its restriction
-- fails before it can relieve Z or write a cache entry under that key.
private def free : Rule :=
  { mkRule "FREE" [binary "EQUAL" x z] with
    hyps := [⟨z, .weak, false, 0⟩, ⟨z, .weak, false, 0⟩]
    criticalHyps := [unary "P" z] }
private def candidates := matchSigmas free target true [unary "P" a, unary "P" b]
private def incoming := Cache.mk true [((y, true), forceTrace box y)]
private def forceCtrl := Control.fromWorld base { sourceWorld with forcingp := true } "DEFAULT"
private def trial (sigmas : List Substitution) :=
  trySigmas forceCtrl assms 0 1 [] target true free sigmas incoming
private def expectedFree : Trace :=
  .conditionalRule (application box target true free [("Z", a), ("X", a)])
    [forceTrace box a, forceTrace box a]
#guard candidates == [[("Z", b), ("X", a)], [("Z", a), ("X", a)]]
#guard (trial candidates).any fun result =>
  result.value.map TraceRecord.encode == some (TraceRecord.encode expectedFree) &&
  result.cache.blocked && (result.cache.lookup b true).isNone
#guard (trial candidates).any fun result =>
  (result.cache.lookup y true).isSome && (result.cache.lookup a true).isSome && !result.limited
#guard (trial candidates).any fun result =>
  (result.value.map (fun trace => keepLast trace.forced)) == some [(forceTrace box a).formula]
#guard (trial (candidates.take 1)).any fun result =>
  result.value.isNone && !result.limited && result.cache.blocked &&
    result.cache.entries.map Prod.fst == incoming.entries.map Prod.fst

#print axioms Syntax.quoteRange_lookup
#print axioms Syntax.checkRestrictions_passed
#print axioms trySigmas_syntaxMiss
#print axioms tryUnconditional_syntaxMiss
#print axioms tryUnconditional_checked_record
#print axioms trySigmas_checked_record
#print axioms Level9.Live.build_from_claims
#print axioms Level10.Live.build_from_live_claims

end Silmaril.Milawa.LiveSyntaxTests
