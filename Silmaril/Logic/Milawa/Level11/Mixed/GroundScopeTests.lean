module

import Silmaril.Logic.Milawa.Level11.Mixed.Thms
import Silmaril.Logic.Milawa.Level9.Mixed.Thms
import Silmaril.Logic.Milawa.Level10.Mixed.Thms
meta import Silmaril.Logic.Milawa.Level11.Mixed.Defs

namespace Silmaril.Milawa.Level11.Mixed.GroundScopeTests

private def overflow := call2 "+" (.quote (.nat 1073741823)) (.quote (.nat 1))
private def ground := unary "F" trueTerm
private def equation : Definition := ⟨"F", ["X"], trueTerm⟩
private def world : World := { index := 1, depth := 2, urwn := 1, defs := [equation] }
private def forward : Clause := [trueTerm, overflow]
private def original : Clause := [ground, overflow]
private def claim (row : Clause) := (clauseFormula row).getD (literal nilTerm)
private def ctx : Context :=
  { arities := Envelope.Source.fixedArities ++ [("+", 2), ("F", 1)]
    axioms := Envelope.Source.axiomGates ++ [equation.equation, literal overflow, claim forward]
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

-- The pinned inherited producer still treats ordinary overflow as a
-- miss. The independent Level 11 tactic guards reject the unsafe attempt.
#guard proofp ctx (input (.node Level10.Wrapper.localMethod (literal overflow) [ax (literal overflow)]
  (.inherited (.crewrite ⟨1, unchanged⟩))))
#guard proofp ctx (input (.node Level9.Wrapper.localMethod (claim original) [ax (claim forward)]
  (.inherited (.inherited (.urewrite ⟨original, forward, "DEFAULT", 1⟩)))))
#guard !(proofp ctx (tacticInput (.crewriteFirst 1 (.live unchanged)) [[overflow]] [[overflow]] (literal overflow)))
#guard !(proofp ctx (tacticInput (.crewriteAll 1 [.live unchanged]) [[overflow]] [[overflow]] (literal overflow)))
#guard !(proofp ctx (tacticInput (.urewriteFirst selected .fast) [original] [forward] (claim original)))
#guard !(proofp ctx (tacticInput (.urewriteAll selected .fast) [original] [forward] (claim original)))

-- A recorded CREWRITE-ALL FAIL row has no evaluator call.
#guard proofp ctx (tacticInput (.crewriteAll 1 [.live closes, .failed [overflow]])
  [[ground], [overflow]] [[overflow]] (literal ground))

private def request (name : String) : Waterfall.Extras :=
  ⟨.nil, "DEFAULT", .cons (.symbol name) .nil, 1, 1, true, true⟩
#guard (Waterfall.recompute ctx [world] (request "UREWRITE") [original]).isNone
#guard (Waterfall.recompute ctx [world] (request "CREWRITE") [[overflow]]).isNone
#guard (Waterfall.recompute ctx [world] (request "CREWRITE-ONCE") [[overflow]]).isNone

#print axioms check_witness

end Silmaril.Milawa.Level11.Mixed.GroundScopeTests
