module

import Silmaril.Logic.Milawa.ClauseRewrite.Live.Thms
import Silmaril.Logic.Milawa.ClauseRewrite.Live.Record.Thms
import Silmaril.Logic.Milawa.Level9.Live.Thms
import Silmaril.Logic.Milawa.Level10.Live.Thms
import Silmaril.Logic.Milawa.Level10.Typed.Thms

meta import Silmaril.Logic.Milawa.Level9.Live.Defs
meta import Silmaril.Logic.Milawa.Level10.Live.Defs

namespace Silmaril.Milawa.LiveRewriteTests

open Level8
open Level1 (Appeal)
open ClauseRewrite.Live

private def x : Term := .var "X"
private def y : Term := .var "Y"
private def z : Term := .var "Z"
private def a : Term := .var "A"
private def b : Term := .var "B"
private def hyp (term : Term) (mode : ForceMode := .never) : Hypothesis := ⟨term, mode, false, 0⟩
private def unary (name : String) (t : Term) : Term := .call name (.cons t .nil)
private def target : Term := binary "F" a b
private def pattern : Term := binary "F" x y
private def lemmaRule (name : String) (lhs rhs : Term) (hyps : List Hypothesis := []) : Rule :=
  ⟨name, "OUTSIDE", hyps, "IFF", lhs, rhs, [], []⟩

private def eqXY := binary "EQUAL" x y
private def criticalRule := { (lemmaRule "CRITICAL" pattern x) with criticalHyps := [eqXY] }
private def eqAB := binary "EQUAL" a b
private def eqZY := binary "EQUAL" z y

-- Extension uses the source accumulator, including the commuted EQUAL
-- pass and removal of identical substitutions within each round.
#guard candidateSigmas criticalRule [] [eqAB, eqZY, eqAB] ==
  [[("X", y), ("Y", z)], [("X", b), ("Y", a)], [("Y", y), ("X", z)], [("Y", b), ("X", a)]]
#guard candidateSigmas criticalRule [] [] == []
#guard matchSigmas (lemmaRule "REPEAT" (binary "F" x x) x) target true [] == []
#guard matchSigmas (lemmaRule "IFF" pattern x) target false [] == []
#guard matchSigmas (lemmaRule "MATCH" pattern x) target true [] == [[("Y", b), ("X", a)]]

private def badPattern := lemmaRule "BAD-PATTERN" (binary "F" x x) y
private def firstAttempt := lemmaRule "FAILS-AFTER-FORCE" pattern y [hyp x .weak, hyp y]
private def picked (rhs : Term) := lemmaRule "CACHE-HIT" pattern rhs [hyp x, hyp x]
private def later := lemmaRule "LATER" pattern y
private def shadowRule := lemmaRule "SHADOW-BUCKET" pattern y
private def rules (rhs : Term) := [badPattern, firstAttempt, picked rhs, later]

private def theory (rhs : Term) : Theory :=
  .node "G" (.node "F" .empty .empty [("OUTSIDE", rules rhs), ("OUTSIDE", [shadowRule])]) .empty []

private def world (rhs : Term) : World :=
  { index := 4, blimit := 1, forcingp := true,
    theories := [("LIVE", theory rhs), ("LIVE", .empty)] }

private def context (rhs : Term) (claims : List Formula) : Context :=
  { arities := [("F", 2), ("IFF", 2), ("EQUAL", 2), ("IF", 3), ("NOT", 1)]
    axioms := literal truthTerm :: claims
    theorems := ((rules rhs ++ [shadowRule]).map Rule.formula) ++
      [RuleTrace.hypothesisSchema, RuleTrace.truthCases true, relationReflexivity true,
        relationTransitivity true, iffTWhenNotNil, iffTWhenNil, transitivityOfIff,
        Inference.notTOrNotNil] }

private def expectedForce (box : Hypbox) : Formula := (forceTrace box a).formula
private def expectedTrace (box : Hypbox) (rhs : Term) : Trace :=
  let app := application box target true (picked rhs) [("Y", b), ("X", a)]
  .conditionalRule app [forceTrace box a, forceTrace box a]

private def ordinary (box : Hypbox) (term : Term) : CcStep :=
  ⟨term, box, .rewrite (failTrace box term true)⟩

private def rewritten (box : Hypbox) (rhs : Term) : CcStep :=
  ⟨target, box, .rewrite (expectedTrace box rhs)⟩

private def axiomProof (formula : Formula) : Appeal := .node .axiom formula [] .none
private def openEarly : Hypbox := ⟨[z, target], []⟩
private def openLate : Hypbox := ⟨[], [z, a]⟩
private def openRecord : List CcStep :=
  [rewritten openLate a, ordinary ⟨[target], [a]⟩ z, rewritten openEarly a]
private def openKeys : Option (List StepRecord) := openRecord.mapM StepRecord.ofStep
private def openForced : List Formula := [expectedForce openLate, expectedForce openEarly]
private def openResidual : Formula := .por (literal a) (.por (literal z) (literal a))
private def openClaims : List Formula := openResidual :: openForced
private def openPlan : Level10.Live.Plan := ⟨⟨[target, z, target], [a, z, a], "LIVE", openForced⟩, openKeys⟩
private def openCtx : Context := context a openClaims
private def openGoal : Formula := .por (literal target) (.por (literal z) (literal target))
private def openWorlds : List World := [world a, { world a with theories := [] }]

-- The first candidate forces A and then fails at B. The chosen candidate
-- has no force modes of its own. It uses both cached A occurrences in order.
#guard (expectedTrace openEarly a).forced == [expectedForce openEarly, expectedForce openEarly]
#guard Level10.Live.claimsGuard openCtx openWorlds 4 openPlan openGoal openClaims
#guard Level10.Live.claimsGuard openCtx openWorlds 4 { openPlan with record := none } openGoal openClaims
#guard !(Level10.Live.claimsGuard openCtx openWorlds 4 openPlan openGoal openClaims.reverse)
#guard !(Level10.Live.claimsGuard openCtx openWorlds 4
  { openPlan with record := openKeys.map List.reverse } openGoal openClaims)
private def wrongSigma : CcStep :=
  let app := application openLate target true (picked a) [("X", a), ("Y", b)]
  ⟨target, openLate, .rewrite (.conditionalRule app [forceTrace openLate a, forceTrace openLate a])⟩
#guard !(Level10.Live.claimsGuard openCtx openWorlds 4
  { openPlan with record := (wrongSigma :: openRecord.tail).mapM StepRecord.ofStep } openGoal openClaims)
#guard !(Level10.Live.claimsGuard openCtx openWorlds.reverse 4 openPlan openGoal openClaims)
#guard (Level10.Live.claimsGuard openCtx [{ world a with assmSecondaryp := true }] 4 openPlan openGoal openClaims)
#guard Level10.Live.claimsGuard openCtx [{ world a with assmDirectp := true }] 4 openPlan openGoal openClaims
#guard (Level10.Live.build openCtx openWorlds 4 openPlan openGoal (openClaims.map axiomProof)).any
  (fun proof => proof.claim == openGoal && proof.checkTree openCtx)

private def closeBox : Hypbox := ⟨[z], [b]⟩
private def closedRecord : List CcStep := [rewritten closeBox truthTerm, ordinary ⟨[target, z], []⟩ b]
private def closedClaims : List Formula := [expectedForce closeBox]
private def closedPlan : Level10.Live.Plan :=
  ⟨⟨[b, target, z], [], "LIVE", closedClaims⟩, closedRecord.mapM StepRecord.ofStep⟩
private def closedGoal : Formula := .por (literal b) (.por (literal target) (literal z))
private def closedCtx : Context := context truthTerm closedClaims

#guard Level10.Live.claimsGuard closedCtx [world truthTerm] 4 closedPlan closedGoal closedClaims
#guard closedPlan.record.isSome
#guard !(Level10.Live.claimsGuard closedCtx [world truthTerm] 4 closedPlan closedGoal [])
#guard (Level10.Live.build closedCtx [world truthTerm] 4 closedPlan closedGoal
  (closedClaims.map axiomProof)).any (fun proof => proof.claim == closedGoal && proof.checkTree closedCtx)

-- A structurally matching unsupported restriction must not cause selection
-- of a later otherwise viable rule.
private def restricted := { (lemmaRule "RESTRICTED" pattern x) with restrictions := [binary "+" (.quote (.nat 1073741823)) (.quote (.nat 1))] }
private def restrictedRun := tryRules (Control.fromWorld openCtx { (world a) with depth := 1 } "LIVE")
  ⟨openEarly, {}⟩ 0 1 [] target true [restricted, later] {}
#guard restrictedRun.isNone

private def g := unary "G" x
private def top (limit : Nat) := lemmaRule "TOP" (unary "F" x) truthTerm [⟨g, .never, true, limit⟩]
private def inner := lemmaRule "INNER" g truthTerm [hyp x .weak]
private def nestedCtrl (limit : Nat) : Control :=
  let theory := Theory.node "F" .empty (.node "G" .empty .empty [("OUTSIDE", [inner])])
    [("OUTSIDE", [top limit])]
  Control.fromWorld {} { index := 0, blimit := 2, forcingp := true, theories := [("LIVE", theory)] } "LIVE"
private def nestedTrace (limit : Nat) :=
  (crewrite (nestedCtrl limit) ⟨⟨[], []⟩, {}⟩ 0 2 [] (unary "F" x) true {}).map (·.value)
private def nestedMethod (trace : Trace) : Option String := do
  let .conditionalRule _ [.conditionalRule _ [relief]] := trace | none
  return relief.method
#guard (nestedTrace 0).bind nestedMethod == some "TRANSITIVITY"
#guard (nestedTrace 1).bind nestedMethod == some "FORCE"
#guard ancestorsCheck g inner [⟨g, inner⟩]
#guard (relieveHyp (nestedCtrl 1) ⟨⟨[], []⟩, {}⟩ 0 2 [⟨g, inner⟩] inner (hyp g) g {}).any
  (fun result => result.limited && result.value.isNone)
#guard ((Cache.mk true []).write x true (failTrace ⟨[], []⟩ x true)).entries.isEmpty
#guard !((Cache.mk true []).write x true (forceTrace ⟨[], []⟩ x)).entries.isEmpty

private def freeRule :=
  { (lemmaRule "FREE" pattern z [hyp z]) with criticalHyps := [unary "P" z] }
private def freeSigmas : List Substitution :=
  matchSigmas freeRule target true [unary "P" truthTerm, unary "P" a, unary "P" a]
private def freeChoice : Option (Substitution × List Term) := do
  let result ← trySigmas (Control.fromWorld {} { index := 0 } "DEFAULT") ⟨⟨[], []⟩, {}⟩ 0 1
    [] target true freeRule freeSigmas {}
  let .conditionalRule app children ← result.value | none
  return (app.sigma, children.map (·.header.rhs))

#guard freeChoice == some ([("Z", truthTerm), ("Y", b), ("X", a)], [truthTerm])

private def falseGoal := binary "EQUAL" truthTerm nilTerm
private def falseRelief (mode : ForceMode) :=
  let ctrl := Control.fromWorld { arities := [("EQUAL", 2)] }
    { index := 0, forcingp := true, depth := 1 } "DEFAULT"
  relieveHyp ctrl ⟨⟨[], []⟩, {}⟩ 0 1 [] inner (hyp falseGoal mode) falseGoal {}
#guard (falseRelief .weak).any (·.value.isNone)
#guard (falseRelief .strong).any (fun result => result.value.any (·.method == "FORCE"))

private def insideRule := { (lemmaRule "INSIDE" pattern x) with kind := "INSIDE" }
private def insideBox : Hypbox := ⟨[z], []⟩
private def insideCtrl : Control :=
  let theory := Theory.node "F" .empty .empty [("INSIDE", [insideRule])]
  Control.fromWorld {} { index := 0, theories := [("DEFAULT", theory)] } "DEFAULT"
private def insideRecord (budget : Nat) : Option TraceRecord := do
  let result ← crewrite insideCtrl ⟨insideBox, {}⟩ budget 0 [] target true {}
  TraceRecord.ofTrace result.value
private def expectedInside (repeatRhs : Bool) : Option TraceRecord :=
  let congr := Trace.congruence ⟨insideBox, target, target, true⟩ .equivByArgs
    [failTrace insideBox a false, failTrace insideBox b false]
  let applied := Trace.conditionalRule (application insideBox target true insideRule [("Y", b), ("X", a)]) []
  let part := transTrace (failTrace insideBox target true) applied
  let result := if repeatRhs then transTrace part (failTrace insideBox a true) else part
  TraceRecord.ofTrace (transTrace congr result)

#guard insideRecord 0 == expectedInside false
#guard insideRecord 1 == expectedInside true
#guard expectedInside false != expectedInside true

private def zero : Term := .quote (.nat 0)
private def contraWorld : World := { index := 8, assmSecondaryp := true }
private def contraCtx : Context :=
  { arities := [("EQUAL", 2)]
    axioms := [EqTrace.equalWhenSame]
    theorems := [EqTrace.notTruthOrNotNil] }
private def contraStep : CcStep :=
  ⟨a, ⟨[zero], []⟩, .contradiction (.node .secondary ⟨zero, nilTerm, false⟩ [])⟩
private def contraPlan : Level10.Live.Plan :=
  ⟨⟨[a, zero], [], "DEFAULT", []⟩, [contraStep].mapM StepRecord.ofStep⟩

#guard Level10.Live.claimsGuard contraCtx [contraWorld] 8 contraPlan contraStep.originalGoal []
#guard contraPlan.record.isSome
#guard (Level10.Live.build contraCtx [contraWorld] 8 contraPlan contraStep.originalGoal []).any
  (fun proof => proof.claim == contraStep.originalGoal && proof.checkTree contraCtx)
#guard (Assumptions.fromBox contraWorld ⟨[zero, x], []⟩).any
  (fun assms => assms.database.contradiction.isSome)

-- The shared evaluator selects the first definition, with exact depth and
-- noexec handling. A reordering of the proven definition table leaves scope.
private def defTrue : Definition := ⟨"D", ["X"], truthTerm⟩
private def defFalse : Definition := ⟨"D", ["X"], nilTerm⟩
private def defs : List Definition := [defTrue, defFalse]
private def defCtx : Context :=
  { arities := [("D", 1)], definitions := defs, axioms := defs.map Definition.equation }
private def defWorld : World := { index := 2, depth := 2, defs := defs }
private def defCall := unary "D" truthTerm
private def evaluate (ctx : Context) (world : World) :=
  tryGround (Control.fromWorld ctx world "DEFAULT") ⟨[], []⟩ defCall true
#guard (evaluate defCtx defWorld).any (fun result => result.any (fun trace => trace.header.rhs == truthTerm))
#guard (evaluate { defCtx with definitions := defs.reverse } defWorld).isNone
#guard (evaluate defCtx { defWorld with depth := 1 }).any Option.isNone
#guard (evaluate defCtx { defWorld with noexec := ["D"] }).any Option.isNone

private def uncond := lemmaRule "UNCOND" (unary "U" x) x
private def uWorld : World :=
  { index := 6, urwn := 1
    theories := [("DEFAULT", .node "U" .empty .empty [("OUTSIDE", [uncond])])] }
private def uOriginal := [unary "U" a, b]
private def uResult := [a, b]
private def uGoal := Formula.por (literal (unary "U" a)) (literal b)
private def uClaim := Formula.por (literal a) (literal b)
private def uCtx : Context :=
  let base := context a [uClaim]
  { base with
    arities := ("U", 1) :: base.arities
    theorems := uncond.formula :: base.theorems }

#guard Level9.Live.claimsGuard uCtx [uWorld] 6 "DEFAULT" uOriginal uResult uGoal [uClaim]
#guard !(Level9.Live.claimsGuard uCtx [uWorld] 6 "DEFAULT" uOriginal uResult uGoal
  [.por (literal b) (literal a)])
#guard !(Level9.Live.claimsGuard uCtx [{ uWorld with urwn := 0 }] 6 "DEFAULT" uOriginal uResult uGoal [uClaim])
#guard ((Level9.Live.compute uCtx [uWorld] 6 "DEFAULT" uOriginal).bind
  (fun computed => computed.build uCtx uResult (axiomProof uClaim))).any
  (fun proof => proof.claim == uGoal && proof.checkTree uCtx)

#print axioms definitionSpine_iff
#print axioms definitionsGuard_of_world
#print axioms hypBudget_lt
#print axioms tryRules_hit
#print axioms tryRules_miss
#print axioms tryRules_unsupported
#print axioms trySigmas_hit
#print axioms TraceRecord.decode_ofTrace
#print axioms StepRecord.decode_steps
#print axioms Level9.Live.compute_spec
#print axioms Level9.Live.build_from_claims
#print axioms Level10.Live.compute_spec
#print axioms Level10.Live.record_of_guard
#print axioms Level10.Live.ordered_of_guard
#print axioms Level10.Live.build_from_claims
#print axioms Level10.Typed.checkedChildren_of_derives

end Silmaril.Milawa.LiveRewriteTests
