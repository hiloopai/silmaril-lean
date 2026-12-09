module

import Silmaril.Logic.Milawa.Level9.Live.Thms
import Silmaril.Logic.Milawa.Level10.Live.Thms
import Silmaril.Logic.Milawa.ClauseRewrite.Live.Assumptions.Thms
import Silmaril.Logic.Milawa.ClauseRewrite.Live.Record.Thms
import Silmaril.Logic.Milawa.ClauseRewrite.Live.Thms
import Silmaril.Logic.Milawa.Level8.Wrapper.Thms

meta import Silmaril.Logic.Milawa.Level9.Live.Defs
meta import Silmaril.Logic.Milawa.Level10.Live.Defs
meta import Silmaril.Logic.Milawa.Level8.Wrapper.Defs

namespace Silmaril.Milawa.LiveIfNotTests

open Level8
open ClauseRewrite.Live
open Level1 (Appeal)

private def a : Term := .var "A"
private def b : Term := .var "B"
private def c : Term := .var "C"
private def x : Term := .var "X"
private def unary (name : String) (arg : Term) : Term := .call name (.cons arg .nil)
private def emptyBox : Hypbox := ⟨[], []⟩
private def emptyAssms : Assumptions := ⟨emptyBox, {}⟩
private def mkRule (name kind : String) (lhs rhs : Term) (hyps : List Hypothesis := []) : Rule :=
  ⟨name, kind, hyps, "IFF", lhs, rhs, [], []⟩
private def axiomProof (f : Formula) : Appeal := .node .axiom f [] .none
private def key (trace : Trace) : TraceRecord := TraceRecord.encode trace
private def base : Context :=
  { arities := [("EQUAL", 2), ("IFF", 2), ("IF", 3), ("NOT", 1), ("BOMB", 1),
      ("P", 1), ("H", 1), ("S", 1), ("K", 1), ("U", 1)]
    axioms := Level8.Wrapper.Source.axiomGates
    theorems := Level8.Wrapper.Source.theoremGates }

private def bomb := unary "BOMB" a
private def restrictedRule : Rule :=
  { mkRule "UNSUPPORTED" "OUTSIDE" (unary "BOMB" x) x with restrictions := [binary "+" (.quote (.nat 1073741823)) (.quote (.nat 1))] }
private def testRule := mkRule "TEST" "OUTSIDE" (unary "P" x) x
private def uWorld : World :=
  { index := 1, urwn := 1, betamode := "ONCE", depth := 1
    theories := [("DEFAULT", .node "BOMB" .empty (.node "P" .empty .empty [("OUTSIDE", [testRule])])
      [("OUTSIDE", [restrictedRule])])] }
private def uCtx : Context :=
  { base with theorems := [restrictedRule.formula, testRule.formula] ++ base.theorems }
private def uCtrl := Control.fromWorld uCtx uWorld "DEFAULT"
private def uTrace (budget : Nat) (term : Term) := urewrite uCtrl budget term true
private def identity (term : Term) : Term := .lambda ["X"] x (.cons term .nil)
private def known := ifTerm truthTerm (identity a) bomb
private def knownFalse := ifTerm nilTerm bomb (identity a)

-- A zero budget fails before dispatch. A positive budget visits the test
-- and selected arm only, without spending a rewrite step at the IF node.
#guard (uTrace 0 known).map key == some (key (failTrace emptyBox known true))
#guard (uTrace 1 known).any (fun trace => trace.method == "IF-SPECIALCASE-T" && trace.header.rhs == a)
#guard (uTrace 1 knownFalse).any (fun trace => trace.method == "IF-SPECIALCASE-NIL" && trace.header.rhs == a)
#guard (uTrace 1 (ifTerm truthTerm bomb a)).isNone
#guard (uTrace 1 (ifTerm a a bomb)).isNone

private def unchanged := ifTerm a b c
private def sameOrig := ifTerm (unary "P" a) b b
private def expectedSame : Trace :=
  .unconditionalIfSame ⟨emptyBox, sameOrig, b, true⟩ (unary "P" a)
    (failTrace emptyBox b true) (failTrace emptyBox b true)
#guard (uTrace 1 sameOrig).map key == some (key expectedSame)
#guard (uTrace 1 unchanged).any (fun trace =>
  trace.method == "UREWRITE-IF-GENERALCASE" && trace.header.rhs == unchanged)
#guard (uTrace 1 (ifTerm a nilTerm truthTerm)).any
  (fun trace => trace.method == "TRANSITIVITY" && trace.header.rhs == notTerm a)
#guard (uTrace 1 (notTerm a)).any (·.method == "EQUIV-BY-ARGS")

private def uOriginal := [known, c]
private def uResult := [a, c]
private def uGoal := Formula.por (literal known) (literal c)
private def uResidual := Formula.por (literal a) (literal c)
private def uLive : Context := { uCtx with axioms := uResidual :: uCtx.axioms }
#guard Level9.Live.claimsGuard uLive [uWorld] 1 "DEFAULT" uOriginal uResult uGoal [uResidual]
#guard !(Level9.Live.claimsGuard uLive [uWorld] 1 "DEFAULT" uOriginal uResult uGoal
  [.por (literal c) (literal a)])
#guard ((Level9.Live.compute uLive [uWorld] 1 "DEFAULT" uOriginal).bind
  (fun computed => computed.build uLive uResult (axiomProof uResidual))).any
  (fun witness => witness.claim == uGoal && witness.checkTree uLive)

-- Level 9 keeps the complete forward residual when the selected IF arm
-- rewrites to an obvious term.
private def uObvious := ifTerm truthTerm truthTerm bomb
private def uObviousCtx : Context := { uLive with axioms := literal truthTerm :: uLive.axioms }
#guard (uTrace 1 uObvious).any (·.header.rhs == truthTerm)
#guard Level9.Live.claimsGuard uObviousCtx [uWorld] 1 "DEFAULT" [uObvious] [truthTerm]
  (literal uObvious) [literal truthTerm]
#guard !(Level9.Live.claimsGuard uObviousCtx [uWorld] 1 "DEFAULT" [uObvious] [truthTerm]
  (literal uObvious) [])
#guard ((Level9.Live.compute uObviousCtx [uWorld] 1 "DEFAULT" [uObvious]).bind
  (fun computed => computed.build uObviousCtx [truthTerm] (axiomProof (literal truthTerm)))).any
  (fun witness => witness.claim == literal uObvious && witness.checkTree uObviousCtx)

private def branchWorld : World := { index := 2, assmSecondaryp := true, assmNegativep := true }
private def branchCtrl := Control.fromWorld base branchWorld "DEFAULT"
private def armTerm := ifTerm a a a
private def yesBox : Hypbox := ⟨[notTerm a], []⟩
private def noBox : Hypbox := ⟨[a], []⟩
private def yesSeed : EqTrace.Tree := .node .negativeIff ⟨truthTerm, a, true⟩ []
private def noSeed : EqTrace.Tree := .node .secondary ⟨nilTerm, a, false⟩ []
private def branchTrace : Trace :=
  .rewriteIf ⟨emptyBox, armTerm, ifTerm a truthTerm nilTerm, true⟩ .conditionalGeneral
    (failTrace emptyBox a true) (.assumptions ⟨yesBox, a, truthTerm, true⟩ yesSeed)
    (.assumptions ⟨noBox, a, nilTerm, true⟩ (eqWeaken noSeed))
#guard (crewrite branchCtrl emptyAssms 0 0 [] armTerm true {}).map (key ∘ RewriteResult.value) ==
  some (key branchTrace)
#guard branchTrace.guard base
#guard (crewrite branchCtrl emptyAssms 0 0 [] unchanged true {}).any
  (fun result => result.value.method == "CREWRITE-IF-GENERALCASE" && result.value.header.rhs == unchanged)
#guard (crewrite branchCtrl emptyAssms 0 0 [] (ifTerm a b b) true {}).any
  (fun result => result.value.method == "CREWRITE-IF-SPECIALCASE-SAME" && result.value.header.rhs == b)
#guard (crewrite branchCtrl emptyAssms 0 0 [] (ifTerm a nilTerm truthTerm) true {}).any
  (fun result => result.value.method == "TRANSITIVITY" && result.value.header.rhs == notTerm a)

private def branchStep : CcStep := ⟨armTerm, emptyBox, .rewrite branchTrace⟩
private def branchResidual := literal branchTrace.header.rhs
private def branchCtx : Context := { base with axioms := branchResidual :: base.axioms }
private def branchPlan : Level10.Live.Plan :=
  ⟨⟨[armTerm], [branchTrace.header.rhs], "DEFAULT", []⟩, [branchStep].mapM StepRecord.ofStep⟩
private def swappedTrace : Trace :=
  match branchTrace with
  | .rewriteIf h kind test yes no => .rewriteIf h kind test no yes
  | trace => trace
private def swappedPlan : Level10.Live.Plan :=
  { branchPlan with record := [{ branchStep with evidence := .rewrite swappedTrace }].mapM StepRecord.ofStep }
#guard branchPlan.record.isSome
#guard Level10.Live.claimsGuard branchCtx [branchWorld] 2 branchPlan (literal armTerm) [branchResidual]
#guard !(Level10.Live.claimsGuard branchCtx [branchWorld] 2 swappedPlan (literal armTerm) [branchResidual])
#guard (Level10.Live.build branchCtx [branchWorld] 2 branchPlan (literal armTerm)
  [axiomProof branchResidual]).any (fun witness => witness.claim == literal armTerm && witness.checkTree branchCtx)

private def niff (lhs rhs : Term) : Term := notTerm (binary "IFF" lhs rhs)
private def orderWorld : World := { index := 3, assmDirectp := true }
private def rightFact := niff b c
private def leftFact := niff a b
private def added : Option Assumptions := do
  let parent ← Assumptions.fromBox orderWorld ⟨[], [rightFact]⟩
  parent.assumeLeft orderWorld leftFact
private def rowTails (assms : Assumptions) : List (List Term) :=
  assms.database.iffsets.map (fun row => row.tail.map (·.ends.rhs))
#guard added.map (·.box) == some ⟨[leftFact], [rightFact]⟩
#guard added.map rowTails == some [[b, c]]
#guard (Assumptions.fromBox orderWorld ⟨[leftFact], [rightFact]⟩).map rowTails == some [[c, b]]

-- A cached parent result for H(b) and a new result from the yes branch
-- both have the same lookup key as the no branch. Neither can cross boxes.
private def hArg := unary "H" b
private def insideRule := mkRule "IF-LOCAL" "INSIDE" (unary "H" x) c [⟨a, .weak, false, 0⟩]
private def cacheWorld : World :=
  { branchWorld with
    blimit := 1
    forcingp := true
    theories := [("DEFAULT", .node "H" .empty .empty [("INSIDE", [insideRule])])] }
private def cacheCtrl := Control.fromWorld base cacheWorld "DEFAULT"
private def inheritedCache : Cache := ⟨true, [((hArg, true), failTrace emptyBox hArg true)]⟩
private def branchCacheResult := crewrite cacheCtrl emptyAssms 0 1 [] (ifTerm a hArg hArg) true inheritedCache
private def arms (trace : Trace) : Option (Term × Term) := do
  let .rewriteIf _ .conditionalGeneral _ yes no := trace | none
  return (yes.header.rhs, no.header.rhs)
#guard (branchCacheResult.bind (arms ∘ RewriteResult.value)) == some (c, hArg)
private def cacheRecords (cache : Cache) := cache.entries.map (fun (entry, trace) => (entry, key trace))
#guard branchCacheResult.any (fun result => result.cache.blocked &&
  cacheRecords result.cache == cacheRecords inheritedCache)

private def condRule := mkRule "CONDITION" "OUTSIDE" (unary "K" x) truthTerm [⟨x, .weak, false, 0⟩]
private def selectRule := mkRule "SELECTED" "OUTSIDE" (unary "S" x) b [⟨x, .never, false, 0⟩]
private def knownWorld : World :=
  { index := 4, blimit := 1, forcingp := true, depth := 1
    theories := [("DEFAULT", .node "K" (.node "BOMB" .empty .empty [("OUTSIDE", [restrictedRule])])
      (.node "S" .empty .empty [("OUTSIDE", [selectRule])]) [("OUTSIDE", [condRule])])] }
private def knownCtrl := Control.fromWorld base knownWorld "DEFAULT"
private def knownResult := crewrite knownCtrl emptyAssms 0 1 [] (ifTerm (unary "K" a) (unary "S" a) bomb) true {}
-- The condition's force is cached under the parent box and reused by the
-- selected branch. The unselected restricted call is unreachable.
#guard knownResult.any (fun result => result.value.method == "IF-SPECIALCASE-T" &&
  result.value.header.rhs == b && (result.cache.lookup a true).isSome)
#guard (crewrite knownCtrl emptyAssms 0 1 [] (ifTerm nilTerm bomb c) true {}).any
  (fun result => result.value.method == "IF-SPECIALCASE-NIL" && result.value.header.rhs == c)
#guard (knownResult.map (fun result => keepLast result.value.forced)) == some [(forceTrace emptyBox a).formula]
#guard (crewrite knownCtrl emptyAssms 0 1 [] (ifTerm a (unary "S" a) bomb) true {}).isNone

private def limitedRule : Rule := { condRule with kind := "INSIDE" }
private def limitedWorld : World :=
  { index := 5, blimit := 1, assmDirectp := true
    theories := [("DEFAULT", .node "K" .empty .empty [("INSIDE", [limitedRule])])] }
private def limitedCtrl := Control.fromWorld base limitedWorld "DEFAULT"
private def limitedTerm := unary "K" a
private def stack : List Ancestor := [⟨a, limitedRule⟩]
private def limitedCall (term : Term) := crewrite limitedCtrl emptyAssms 0 1 stack term true {}
#guard (limitedCall limitedTerm).any (·.limited)
#guard (limitedCall (ifTerm limitedTerm b b)).any (fun result => !result.limited &&
  result.value.method == "CREWRITE-IF-SPECIALCASE-SAME")
#guard (limitedCall (ifTerm limitedTerm b c)).any (fun result => result.limited &&
  result.value.method == "CREWRITE-IF-GENERALCASE")
#guard (limitedCall (ifTerm limitedTerm nilTerm truthTerm)).any (·.limited)
#guard (limitedCall (ifTerm a limitedTerm limitedTerm)).any (·.limited)

private def notTrace (arg : Term) := crewrite branchCtrl emptyAssms 0 0 [] (notTerm arg) true {}
#guard (notTrace nilTerm).any (fun result => result.value.method == "NOT" && result.value.header.rhs == truthTerm)
#guard (notTrace truthTerm).any (fun result => result.value.method == "NOT" && result.value.header.rhs == nilTerm)
#guard (notTrace a).any (fun result => result.value.method == "NOT" && result.value.header.rhs == notTerm a)
#guard (notTrace (.quote (.nat 2))).any (fun result => result.value.header.rhs == notTerm (.quote (.nat 2)))
private def notBox : Hypbox := ⟨[niff truthTerm (notTerm a)], []⟩
private def assumedNot : Option (RewriteResult Trace) := do
  let assms ← Assumptions.fromBox orderWorld notBox
  crewrite (Control.fromWorld base orderWorld "DEFAULT") assms 0 0 [] (notTerm a) true {}
#guard assumedNot.any (fun result => result.value.method == "TRANSITIVITY" &&
  result.value.header.rhs == truthTerm && result.value.guard base && result.cache.entries.isEmpty)
private def limitedNot : Option (RewriteResult Trace) := do
  let assms ← Assumptions.fromBox limitedWorld ⟨[niff truthTerm (notTerm limitedTerm)], []⟩
  crewrite limitedCtrl assms 0 1 stack (notTerm limitedTerm) true {}
#guard (limitedCall (notTerm limitedTerm)).any (·.limited)
#guard limitedNot.any (fun result => !result.limited && result.value.header.rhs == truthTerm)

private def closedNot := notTerm nilTerm
private def notHeader : TraceHeader := ⟨⟨[c], []⟩, closedNot, truthTerm, true⟩
private def notStep (extras : Object) : CcStep :=
  ⟨closedNot, notHeader.box, .rewrite (.not notHeader (failTrace notHeader.box nilTerm true) extras)⟩
private def notGoal := (notStep .nil).originalGoal
private def notPlan (extras : Object) : Level10.Live.Plan :=
  ⟨⟨[closedNot, c], [], "DEFAULT", []⟩, [notStep extras].mapM StepRecord.ofStep⟩
#guard Level10.Live.claimsGuard base [orderWorld] 3 (notPlan .nil) notGoal []
#guard !(Level10.Live.claimsGuard base [orderWorld] 3 (notPlan (.symbol "EXTRA")) notGoal [])
#guard (Level10.Live.build base [orderWorld] 3 (notPlan .nil) notGoal []).any
  (fun witness => witness.claim == notGoal && witness.checkTree base)

private def binaryIf := binary "IF" a b
private def binaryNot := binary "NOT" a b
#guard (uTrace 1 binaryIf).any (·.method == "EQUIV-BY-ARGS")
#guard (crewrite branchCtrl emptyAssms 0 0 [] binaryIf true {}).any (·.value.method == "TRANSITIVITY")
#guard (crewrite branchCtrl emptyAssms 0 0 [] binaryNot true {}).any (·.value.method == "TRANSITIVITY")
#guard (Level9.Live.compute uCtx [uWorld] 1 "DEFAULT" [binaryIf]).isNone
#guard (Level10.Live.compute base [branchWorld] 2 ⟨⟨[binaryNot], [binaryNot], "DEFAULT", []⟩, none⟩).isNone

#print axioms TraceRecord.decode_ofTrace
#print axioms TraceRecord.decode_encode
#print axioms StepRecord.decode_steps
#print axioms Assumptions.assumeLeft_spec
#print axioms urewrite_zero
#print axioms crewrite_if_quoted
#print axioms Level9.Live.build_from_claims
#print axioms Level10.Live.compute_spec
#print axioms Level10.Live.build_from_live_claims

end Silmaril.Milawa.LiveIfNotTests
