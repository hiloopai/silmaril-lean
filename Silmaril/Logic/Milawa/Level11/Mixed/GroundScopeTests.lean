module

import Silmaril.Logic.Milawa.Level11.Mixed.Thms
import Silmaril.Logic.Milawa.Level9.Mixed.Thms
import Silmaril.Logic.Milawa.Level10.Mixed.Thms
import Silmaril.Logic.Milawa.Level11.Waterfall.Thms
import Silmaril.Logic.Milawa.Level11.Rewrite.Conditional.TacticPlan.Thms
import Silmaril.Logic.Milawa.ClauseRewrite.Live.Thms
import Silmaril.Logic.Milawa.ClauseRewrite.Live.GroundRuntime.Thms
meta import Silmaril.Logic.Milawa.Level11.Mixed.Defs

namespace Silmaril.Milawa.Level11.Mixed.GroundScopeTests

private def overflow := call2 "+" (.quote (.nat 1073741823)) (.quote (.nat 1))
private def under := call2 "+" (.quote (.nat 1073741822)) (.quote (.nat 1))
private def ground := unary "F" trueTerm
private def equation : Definition := ⟨"F", ["X"], trueTerm⟩
private def world : World := { index := 1, depth := 2, urwn := 1, defs := [equation] }
private def formerForward : Clause := [trueTerm, overflow]
private def original : Clause := [ground, overflow]
private def claim (row : Clause) := (clauseFormula row).getD (literal nilTerm)
private def ctx : Context :=
  { arities := Envelope.Source.fixedArities ++ [("+", 2), ("F", 1)]
    axioms := Envelope.Source.axiomGates ++ [equation.equation, literal overflow, claim formerForward]
    theorems := Envelope.Source.theoremGates }

private def ax (f : Formula) : Core := .node .axiom f [] (.inherited (.inherited
  (.inherited (.inherited (.inherited (.inherited .none))))))

private def input (core : Core) (selectedWorld : World := world) : Appeal :=
  ⟨"LEVEL11.PROOFP", core.claim, [], some ⟨[], [selectedWorld], core⟩⟩

private def tacticInput (tactic : Tactic) (old current : Goals) (root : Formula)
    (selectedWorld : World := world) : Appeal :=
  input (.node Envelope.localMethod root (current.map (ax ∘ claim))
    (.skeleton (.step current tactic (.original old)))) selectedWorld

private def unchanged : Level10.Live.Plan :=
  ⟨⟨[overflow], [overflow], "DEFAULT", []⟩, none⟩
private def closes : Level10.Live.Plan := ⟨⟨[ground], [], "DEFAULT", []⟩, none⟩
private def selected : Rewrite.Unconditional.Selection := ⟨"DEFAULT", 1⟩

-- The repaired inherited paths admit the below-bound value and reject
-- the former residuals after a reached ordinary overflow.
private def closesUnder : Level10.Live.Plan := ⟨⟨[under], [], "DEFAULT", []⟩, none⟩
#guard proofp ctx (input (.node Level10.Wrapper.localMethod (literal under) []
  (.inherited (.crewrite ⟨1, closesUnder⟩))))
#guard proofp ctx (input (.node Level9.Wrapper.localMethod (literal under) [ax (literal trueTerm)]
  (.inherited (.inherited (.urewrite ⟨[under], [trueTerm], "DEFAULT", 1⟩)))))
#guard !(proofp ctx (input (.node Level10.Wrapper.localMethod (literal overflow) [ax (literal overflow)]
  (.inherited (.crewrite ⟨1, unchanged⟩)))))
#guard !(proofp ctx (input (.node Level9.Wrapper.localMethod (claim original) [ax (claim formerForward)]
  (.inherited (.inherited (.urewrite ⟨original, formerForward, "DEFAULT", 1⟩))))))
#guard !(proofp ctx (tacticInput (.crewriteFirst 1 (.live unchanged)) [[overflow]] [[overflow]] (literal overflow)))
#guard !(proofp ctx (tacticInput (.crewriteAll 1 [.live unchanged]) [[overflow]] [[overflow]] (literal overflow)))
#guard !(proofp ctx (tacticInput (.urewriteFirst selected .fast) [original] [formerForward] (claim original)))
#guard !(proofp ctx (tacticInput (.urewriteAll selected .fast) [original] [formerForward] (claim original)))

#guard proofp ctx (tacticInput (.crewriteFirst 1 (.live closesUnder)) [[under]] [] (literal under))
#guard proofp ctx (tacticInput (.crewriteAll 1 [.live closesUnder]) [[under]] [] (literal under))
#guard proofp ctx (tacticInput (.urewriteFirst selected .fast) [[under]] [[trueTerm]] (literal under))
#guard proofp ctx (tacticInput (.urewriteAll selected .fast) [[under]] [[trueTerm]] (literal under))

-- A recorded CREWRITE-ALL FAIL row has no evaluator call.
#guard proofp ctx (tacticInput (.crewriteAll 1 [.live closes, .failed [overflow]])
  [[ground], [overflow]] [[overflow]] (literal ground))

private def request (name : String) : Waterfall.Extras :=
  ⟨.nil, "DEFAULT", .cons (.symbol name) .nil, 1, 1, true, true⟩

private def waterfall (name : String) (step : Waterfall.Waterstep) : Tactic :=
  .waterfall { request name with records := .cons step .nil }

private def waterfallUnder : Appeal := tacticInput
  (waterfall "UREWRITE" (.urewrite [under] ⟨"DEFAULT", .fast⟩ (.cons (Waterfall.stop [trueTerm]) .nil)))
  [[under]] [[trueTerm]] (literal under)

#guard proofp ctx waterfallUnder
#guard proofp ctx (tacticInput (waterfall "CREWRITE" (.crewrite closesUnder .nil))
  [[under]] [] (literal under))
#guard proofp ctx (tacticInput (waterfall "CREWRITE-ONCE" (.crewrite closesUnder .nil))
  [[under]] [] (literal under))

#guard (Waterfall.recompute ctx [world] (request "UREWRITE") [original]).isNone
#guard (Waterfall.recompute ctx [world] (request "CREWRITE") [[overflow]]).isNone
#guard (Waterfall.recompute ctx [world] (request "CREWRITE-ONCE") [[overflow]]).isNone
#guard !(proofp ctx (tacticInput
  (waterfall "UREWRITE" (.urewrite original ⟨"DEFAULT", .fast⟩ (.cons (Waterfall.stop formerForward) .nil)))
  [original] [formerForward] (claim original)))
#guard !(proofp ctx (tacticInput (waterfall "CREWRITE"
  (.crewrite unchanged (.cons (Waterfall.stop [overflow]) .nil)))
  [[overflow]] [[overflow]] (literal overflow)))
#guard !(proofp ctx (tacticInput (waterfall "CREWRITE-ONCE" (Waterfall.stop [overflow]))
  [[overflow]] [[overflow]] (literal overflow)))

example (accepted : proofp ctx waterfallUnder = true) :
    ∃ proof, Level1.level.Accepts ctx proof (literal under) :=
  check_witness (input := waterfallUnder) (accepts_iff.mpr ⟨accepted, rfl⟩)

private def top := Term.quote (.nat 1073741823)
private def below := Term.quote (.nat 1073741822)
private def inc (arg : Term) := call2 "+" arg (.quote (.nat 1))
private def x := Term.var "X"
private def increment : Definition := ⟨"INC", ["X"], inc x⟩
private def shadow : Definition := ⟨"INC", ["X"], x⟩
private def lazy : Definition := ⟨"LAZY", ["X"], ifTerm trueTerm x (inc x)⟩
private def eager : Definition :=
  ⟨"EAGER", ["X"], call2 "ABSENT" (.call "MISSING" .nil) (inc x)⟩
private def toAdd : Rule := ⟨"TO-ADD", "OUTSIDE", [], "IFF", unary "G" x, inc x, [], []⟩
private def relief : Rule :=
  ⟨"RELIEVE-ADD", "OUTSIDE", [⟨inc x, .never, false, 0⟩], "IFF", unary "H" x, x, [], []⟩
private def rules : Theory :=
  .node "G" .empty (.node "H" .empty .empty [("OUTSIDE", [relief])]) [("OUTSIDE", [toAdd])]
private def nestedWorld : World :=
  { world with
    depth := 2, urwn := 2, rlimit := 1, blimit := 1, liftlimit := 1, splitlimit := 1
    defs := [increment, shadow, lazy, eager], theories := [("DEFAULT", rules), ("DEFAULT", .empty)] }
private def nestedCtx : Context :=
  { ctx with
    arities := ctx.arities ++ [("INC", 1), ("LAZY", 1), ("EAGER", 1), ("ABSENT", 2),
      ("MISSING", 0), ("G", 1), ("H", 1), ("-", 2)]
    axioms := ctx.axioms ++ nestedWorld.defs.map Definition.equation
    theorems := ctx.theorems ++ [toAdd.formula, relief.formula] }

private def fastPlan (before prime : Clause) : Level10.Live.Plan := ⟨⟨before, prime, "DEFAULT", []⟩, none⟩
private def forwardInput (term : Term) : Appeal :=
  tacticInput (.urewriteFirst selected .fast) [[term]] [[trueTerm]] (literal term) nestedWorld
private def closeInput (term : Term) : Appeal :=
  tacticInput (.crewriteFirst 1 (.live (fastPlan [term] []))) [[term]] [] (literal term) nestedWorld

-- These reach arithmetic through recursive arguments, NFIX, a substituted
-- definition body, the selected IF arm, a lambda, and an ordinary rule RHS.
private def admitted : List Term :=
  [inc (call2 "-" top (.quote (.nat 1))), inc (.quote (.cons .truth .nil)),
    unary "INC" below, unary "LAZY" top,
    .lambda ["X"] (inc x) (.cons below .nil), unary "G" below, unary "H" below]

#guard worldsOk nestedCtx [nestedWorld]
#guard admitted.all (proofp nestedCtx ∘ closeInput)
#guard admitted.dropLast.all (proofp nestedCtx ∘ forwardInput)
#guard proofp nestedCtx (tacticInput (.urewriteAll selected .fast) [[unary "INC" below]]
  [[trueTerm]] (literal (unary "INC" below)) nestedWorld)
#guard proofp nestedCtx (tacticInput (.crewriteAll 1 [.live (fastPlan [unary "INC" below] [])])
  [[unary "INC" below]] [] (literal (unary "INC" below)) nestedWorld)
#guard proofp nestedCtx (tacticInput
  (waterfall "CREWRITE" (.crewrite (fastPlan [unary "INC" below] []) .nil))
  [[unary "INC" below]] [] (literal (unary "INC" below)) nestedWorld)
#guard proofp nestedCtx (tacticInput
  (waterfall "UREWRITE" (.urewrite [unary "INC" below] ⟨"DEFAULT", .fast⟩
    (.cons (Waterfall.stop [trueTerm]) .nil)))
  [[unary "INC" below]] [[trueTerm]] (literal (unary "INC" below)) nestedWorld)

-- Only the first definition with this name is evaluated.
#guard proofp nestedCtx (tacticInput (.crewriteFirst 1 (.live (fastPlan [unary "INC" top] [])))
  [[unary "INC" top]] [] (literal (unary "INC" top)) { nestedWorld with defs := nestedWorld.defs.reverse })

private def closedPair (term : Term) : Clause := [term, unary "NOT" term]
private def splitAfter (tags : List String) (row : Clause) (fast : Bool := true) : Waterfall.Extras :=
  { request "NOLIFT-SPLIT" with
    records := .cons (.node "SPLIT" row (Waterfall.splitExtras ⟨false, 1, 1⟩) .nil) .nil
    strategy := (tags ++ ["NOLIFT-SPLIT"]).foldr (fun name tail => .cons (.symbol name) tail) .nil
    cfast := fast
    ufast := fast }
private def splitInput (tags : List String) (row : Clause) (fast : Bool := true) : Appeal :=
  tacticInput (.waterfall (splitAfter tags row fast)) [row] [] (claim row) nestedWorld

private def contexts := [nestedWorld]
private def live := Level9.Mixed.worldContext nestedCtx contexts 1
private def ordinaryMiss := closedPair (unary "EAGER" below)
private def hardRows : List Clause :=
  [unary "INC" top, unary "G" top, unary "EAGER" top].map closedPair
private def rewriteTags := ["UREWRITE", "CREWRITE", "CREWRITE-ONCE"]

-- The same suffix can close each row. EAGER misses below the bound and
-- reaches its second argument after that first argument misses.
#guard proofp nestedCtx (splitInput [] ordinaryMiss)
#guard [false, true].all fun fast =>
  (rewriteTags.all (fun tag => proofp nestedCtx (splitInput [tag] ordinaryMiss fast))) &&
    Rewrite.Conditional.TacticPlan.make nestedCtx contexts 1 "DEFAULT" fast ordinaryMiss ==
      some (.failed ordinaryMiss)
#guard hardRows.all fun row =>
  proofp nestedCtx (splitInput [] row) &&
    (Level9.Live.compute live contexts 1 "DEFAULT" row).isNone &&
    (Level10.Live.compute live contexts 1 (fastPlan row [])).isNone &&
    [false, true].all (fun fast => rewriteTags.all fun tag =>
      (Waterfall.recompute nestedCtx contexts (splitAfter [tag] row fast) [row]).isNone &&
        !(proofp nestedCtx (splitInput [tag] row fast)))

-- In the conditional engines the matched rule hypothesis is reached too.
private def hardHyp := closedPair (unary "H" top)
#guard proofp nestedCtx (splitInput ["UREWRITE"] hardHyp)
#guard (Level10.Live.compute live contexts 1 (fastPlan hardHyp [])).isNone
#guard !(proofp nestedCtx (splitInput ["CREWRITE"] hardHyp))
#guard !(proofp nestedCtx (splitInput ["CREWRITE-ONCE"] hardHyp))

example (accepted : proofp nestedCtx (closeInput (unary "INC" below)) = true) :
    ∃ proof, Level1.level.Accepts nestedCtx proof (literal (unary "INC" below)) :=
  check_witness (input := closeInput (unary "INC" below)) (accepts_iff.mpr ⟨accepted, rfl⟩)

#print axioms check_witness
#print axioms ClauseRewrite.Live.GroundRuntime.attemptArgs_join
#print axioms ClauseRewrite.Live.GroundRuntime.attempt_add
#print axioms ClauseRewrite.Live.GroundRuntime.attempt_call
#print axioms ClauseRewrite.Live.GroundRuntime.attempt_if
#print axioms ClauseRewrite.Live.GroundRuntime.attempt_lambda
#print axioms ClauseRewrite.Live.tryGround_attempt
#print axioms ClauseRewrite.Live.relieveHyp_ground_abort
#print axioms Rewrite.Conditional.TacticPlan.failed_spec
#print axioms Waterfall.scan_crewrite_abort
#print axioms Waterfall.scan_crewrite_fail
#print axioms Waterfall.scan_urewrite_abort
#print axioms Waterfall.scan_urewrite_unchanged

end Silmaril.Milawa.Level11.Mixed.GroundScopeTests
