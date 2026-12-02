module

import Silmaril.Logic.Milawa.Level11.Mixed.Thms
import Silmaril.Logic.Milawa.Level9.Mixed.Thms
import Silmaril.Logic.Milawa.Level10.Mixed.Thms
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

private def input (core : Core) : Appeal :=
  ⟨"LEVEL11.PROOFP", core.claim, [], some ⟨[], [world], core⟩⟩

private def tacticInput (tactic : Tactic) (old current : Goals) (root : Formula) : Appeal :=
  input (.node Envelope.localMethod root (current.map (ax ∘ claim))
    (.skeleton (.step current tactic (.original old))))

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

-- These direct inputs reach the repair. Nested additions keep the scope gate.
#guard Rewrite.groundInScope [world] 1 "DEFAULT" [overflow]
#guard !(Rewrite.groundInScope [world] 1 "DEFAULT" [unary "F" under])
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

#print axioms check_witness

end Silmaril.Milawa.Level11.Mixed.GroundScopeTests
