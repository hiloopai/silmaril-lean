module

import Silmaril.Logic.Milawa.ClauseRewrite.Live.Assumptions.Thms
import Silmaril.Logic.Milawa.ClauseRewrite.Live.Record.Thms
import Silmaril.Logic.Milawa.Level10.Live.Thms
import Silmaril.Logic.Milawa.Level8.Wrapper.Thms
import Silmaril.Logic.Milawa.ClauseRules.Level7.Context.Thms

meta import Silmaril.Logic.Milawa.Level10.Live.Defs
meta import Silmaril.Logic.Milawa.Level8.Wrapper.Defs

namespace Silmaril.Milawa.LiveAssumptionsTests

open Level8
open Level1 (Appeal)
open ClauseRewrite.Live

private def a : Term := .var "A"
private def b : Term := .var "B"
private def c : Term := .var "C"
private def d : Term := .var "D"
private def e : Term := .var "E"
private def x : Term := .var "X"
private def z : Term := .var "Z"
private def litEq (mode : Bool) (left right : Term) : Term :=
  notTerm (binary (EqTrace.relationName mode) left right)
private def seed (mode : Bool) (left right : Term) : EqTrace.Tree :=
  .node (if mode then .directIff else .primary) ⟨left, right, mode⟩ []
private def key (trace : EqTrace.Tree) : EqTraceRecord := EqTraceRecord.ofTree trace
private def keys (row : Eqset) : List EqTraceRecord := row.tail.map key
private def endpoints (row : Eqset) : List Term := row.tail.map (·.ends.rhs)

private def rowA : Eqset := ⟨a, false, [seed false a c, seed false a b]⟩
private def rowD : Eqset := ⟨d, false, [seed false d e]⟩
private def rowB : Eqset := ⟨b, false, [seed false b e]⟩
private def rowC : Eqset := ⟨c, false, [seed false c d]⟩

-- Both joins preserve revappend order and transport the bridge through a
-- nonrepresentative endpoint. The bridge itself is absent from the tail.
private def joinLeft := rowA.join rowD (seed false c e)
private def bridgeLeft := eqTrans3 false (eqTrans1 false (seed false a c) (seed false c e)) (seed false d e)
#guard joinLeft.map (·.head) == some a
#guard joinLeft.map endpoints == some [b, c, e]
#guard joinLeft.map keys == some ([seed false a b, seed false a c,
  eqTrans1 false bridgeLeft (seed false d e)].map key)
private def joinRight := rowC.join rowB (seed false c e)
private def bridgeRight := eqTrans3 false (seed false b e) (seed false c e)
#guard joinRight.map (·.head) == some b
#guard joinRight.map keys == some ([eqTrans1 false bridgeRight (seed false c d), seed false b e].map key)

-- Extend a row from a nonrepresentative on either side and leave a row
-- unchanged if an edge already connects two of its members.
#guard keys (rowA.extend (seed false c e)) ==
  ([eqTrans1 false (seed false a c) (seed false c e), seed false a c, seed false a b].map key)
#guard keys (rowC.extend (seed false b d)) ==
  ([eqTrans3 false (seed false b d) (seed false c d),
    eqTrans1 false (eqTrans3 false (seed false b d) (seed false c d)) (seed false c d)].map key)
#guard (extendEqsets [rowD, rowA] (seed false b c)).map (List.map (·.head)) == some [d, a]

private def eqWorld : World := { index := 15, assmPrimaryp := true, assmDirectp := true }
private def abBox : Hypbox := ⟨[litEq false a b], []⟩
private def abLookup (mode : Bool) := (Assumptions.fromBox eqWorld abBox).bind
  (fun assumptions => assumptions.database.tryEquiv b mode)
#guard (abLookup false).map key == some (key (seed false a b))
#guard (abLookup true).map key == some (key (eqWeaken (seed false a b)))
#guard ((Assumptions.fromBox eqWorld abBox).bind (fun assumptions =>
  assumptions.database.tryEquiv a true)).isNone
#guard ((Assumptions.fromBox { eqWorld with assmDirectp := false } abBox).bind
  (fun assumptions => assumptions.database.tryEquiv b true)).isNone

private def ranked : Term := .quote (.symbol "S")
private def leftFact := litEq true nilTerm b
private def rightFact := litEq true ranked truthTerm
private def joinFact := litEq true nilTerm ranked
private def rightProof := seed true ranked truthTerm
private def joinProof := seed true nilTerm ranked
private def joinedContradiction := eqTrans1 true joinProof rightProof
private def joinWorld : World := { index := 16, assmDirectp := true }
private def splitBox : Hypbox := ⟨[rightFact, leftFact], [joinFact]⟩

-- The right fold inserts the bridge last. Before the bridge there is no
-- contradiction. Its transported spoke is the first contradictory trace.
#guard (Assumptions.fromBox joinWorld { splitBox with right := [] }).any
  (fun assms => assms.database.contradiction.isNone)
#guard ((Assumptions.fromBox joinWorld splitBox).bind (·.database.contradiction)).map key ==
  some (key joinedContradiction)
#guard ((Assumptions.fromBox joinWorld { splitBox with right := [litEq true nilTerm truthTerm, joinFact] }).bind
  (·.database.contradiction)).map key == some (key joinedContradiction)

private def liveBase : Context :=
  { arities := [("EQUAL", 2), ("IFF", 2), ("IF", 3), ("NOT", 1), ("F", 1), ("P", 1)]
    axioms := Level8.Wrapper.Source.axiomGates
    theorems := Level8.Wrapper.Source.theoremGates }
private theorem live : Level8.Wrapper.SourceContext liveBase :=
  (Level8.Wrapper.checkContext_iff liveBase).mp (by decide)

private def lookupTrace : Trace := .assumptions ⟨abBox, b, a, true⟩ (eqWeaken (seed false a b))

example : ∃ proof, lookupTrace.compile liveBase [] = some proof ∧
    Level1.level.Accepts liveBase proof lookupTrace.formula :=
  Assumptions.trace_witness live.toLevel7.toLevel6
    (assms := (Assumptions.fromBox eqWorld abBox).getD ⟨abBox, {}⟩) (term := b) (iffp := true)
    rfl (by decide)

private def closeBox : Hypbox := ⟨[joinFact, rightFact, leftFact], []⟩
private def joinedStep : CcStep := ⟨x, closeBox, .contradiction joinedContradiction⟩
private def closeFields : Level10.PlanFields := ⟨[x, joinFact, rightFact, leftFact], [], "DEFAULT", []⟩
private def closePlan : Level10.Live.Plan := ⟨closeFields, [joinedStep].mapM StepRecord.ofStep⟩
#guard closePlan.record.isSome
#guard Level10.Live.claimsGuard liveBase [joinWorld] 16 closePlan joinedStep.originalGoal []
#guard Level10.Live.claimsGuard liveBase [joinWorld] 16 { closePlan with record := none } joinedStep.originalGoal []
private def wrongJoin : EqTrace.Tree := .node .trans1 joinedContradiction.ends [rightProof, joinProof]
#guard !(Level10.Live.claimsGuard liveBase [joinWorld] 16
  { closePlan with record := [{ joinedStep with evidence := .contradiction wrongJoin }].mapM StepRecord.ofStep }
  joinedStep.originalGoal [])
#guard (Level10.Live.build liveBase [joinWorld] 16 closePlan joinedStep.originalGoal []).any
  (fun proof => proof.claim == joinedStep.originalGoal && proof.checkTree liveBase)

example : ∃ (children : List Appeal) (proof : Appeal),
    children.map Appeal.claim = [] ∧
    Level10.Live.build liveBase [joinWorld] 16 closePlan joinedStep.originalGoal children = some proof ∧
    Level1.level.Accepts liveBase proof joinedStep.originalGoal :=
  Level10.Live.build_from_live_claims live (by decide) (by simp)

private def negBox : Hypbox := ⟨[notTerm a, notTerm b, notTerm a], [c, notTerm d]⟩
private def truthWorld : World := { index := 17, assmSecondaryp := true, assmNegativep := true }
#guard (Assumptions.fromBox truthWorld negBox).map (·.database.trueTerms) == some [notTerm c, d, b, a]

-- A computed equal-NIL row supplies a genuinely free binding. An IFF row
-- discharges its instantiated hypothesis through ASSUMPTIONS before budget logic.
private def unary (name : String) (term : Term) : Term := .call name (.cons term .nil)
private def freeHyp := unary "P" z
private def trueFact := notTerm (unary "P" a)
private def freeRule : Rule :=
  ⟨"FREE", "OUTSIDE", [⟨freeHyp, .never, false, 0⟩], "IFF", unary "F" x, truthTerm, [], [freeHyp]⟩
private def freeWorld : World :=
  { truthWorld with
    index := 18
    blimit := 2
    theories := [("DEFAULT", .node "F" .empty .empty [("OUTSIDE", [freeRule])])] }
private def freeCtx : Context := { liveBase with theorems := freeRule.formula :: liveBase.theorems }
private def freeBox : Hypbox := ⟨[trueFact], []⟩
private def expectedHyp : EqTrace.Tree := .node .negativeIff ⟨truthTerm, unary "P" a, true⟩ []
private def expectedRelief : Trace := .assumptions ⟨freeBox, unary "P" a, truthTerm, true⟩ expectedHyp
private def freeTrace : Trace :=
  .conditionalRule (application freeBox (unary "F" b) true freeRule [("Z", a), ("X", b)]) [expectedRelief]
private def freeStep : CcStep := ⟨unary "F" b, freeBox, .rewrite freeTrace⟩
private def freePlan : Level10.Live.Plan :=
  ⟨⟨[unary "F" b, trueFact], [], "DEFAULT", []⟩, [freeStep].mapM StepRecord.ofStep⟩
#guard freePlan.record.isSome
#guard Level10.Live.claimsGuard freeCtx [freeWorld] 18 freePlan freeStep.originalGoal []
#guard !(Level10.Live.claimsGuard freeCtx [{ freeWorld with assmSecondaryp := false }] 18
  freePlan freeStep.originalGoal [])
#guard (Level10.Live.build freeCtx [freeWorld] 18 freePlan freeStep.originalGoal []).any
  (fun proof => proof.claim == freeStep.originalGoal && proof.checkTree freeCtx)

private def call := unary "F" a
private def callBox : Hypbox := ⟨[litEq true truthTerm call], []⟩
private def callResult : Option TraceRecord := do
  let assms ← Assumptions.fromBox joinWorld callBox
  let result ← crewrite (Control.fromWorld liveBase joinWorld "DEFAULT") assms 0 0 [] call true {}
  TraceRecord.ofTrace result.value
private def callExpected : Option TraceRecord :=
  let congr := Trace.congruence ⟨callBox, call, call, true⟩ .equivByArgs [failTrace callBox a false]
  let assumed := Trace.assumptions ⟨callBox, call, truthTerm, true⟩ (seed true truthTerm call)
  TraceRecord.ofTrace (transTrace congr (transTrace (failTrace callBox call true) assumed))
#guard callResult == callExpected

private def falseRelief (mode : ForceMode) : Option (Attempt Trace) := do
  let world := { joinWorld with forcingp := true }
  let assms ← Assumptions.fromBox world ⟨[litEq true nilTerm a], []⟩
  relieveHyp (Control.fromWorld freeCtx world "DEFAULT") assms 0 0 []
    freeRule ⟨a, mode, false, 0⟩ a {}
#guard (falseRelief .weak).any (·.value.isNone)
#guard (falseRelief .strong).any (fun result => result.value.any (·.method == "FORCE"))
#guard (crewrite (Control.fromWorld liveBase joinWorld "DEFAULT") ⟨callBox, {}⟩ 0 0 []
  (notTerm a) true {}).isNone

#print axioms Eqdatabase.tryEquiv_rhs
#print axioms Eqdatabase.extend_preserves_contradiction
#print axioms Assumptions.trace_spec
#print axioms Assumptions.trace_witness
#print axioms EqTraceRecord.decode_ofTree
#print axioms StepRecord.decode_steps
#print axioms Level10.Live.compute_spec
#print axioms Level10.Live.ordered_of_guard
#print axioms Level10.Live.build_from_live_claims

end Silmaril.Milawa.LiveAssumptionsTests
