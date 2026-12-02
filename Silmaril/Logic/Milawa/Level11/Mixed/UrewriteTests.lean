module

import Silmaril.Logic.Milawa.Level11.Mixed.Thms
import Silmaril.Logic.Milawa.Level11.History.Thms
import Silmaril.Logic.Milawa.Level11.Rewrite.Unconditional.Thms
import Silmaril.Logic.Milawa.Level9.Mixed.Thms
meta import Silmaril.Logic.Milawa.Level11.Mixed.Defs

namespace Silmaril.Milawa.Level11.Mixed.UrewriteTests

open Rewrite.Unconditional (Selection Mode FirstMode AllMode)
open ClauseRewrite.Live (TraceRecord)
open Level9.Mixed (Tree)

set_option maxRecDepth 4096

private def a : Term := .var "A"
private def b : Term := .var "B"
private def c : Term := .var "C"
private def target := unary "F" trueTerm
private def tDef : Definition := ⟨"F", ["X"], trueTerm⟩
private def nDef : Definition := ⟨"F", ["X"], nilTerm⟩
private def selected : World := { index := 5, urwn := 1, depth := 2, defs := [tDef, nDef] }
private def shadow : World := { selected with defs := [nDef, tDef] }
private def worlds := [selected, shadow]
private def selection : Selection := ⟨"DEFAULT", 5⟩

private def before : Clause := [a, target, b]
private def forward : Clause := [a, trueTerm, b]
private def tail : Goals := [[c], [trueTerm], [c]]
private def firstOld : Goals := before :: tail
private def firstCurrent : Goals := forward :: tail
private def allOld : Goals := firstOld ++ [[target]]
private def allCurrent : Goals := firstCurrent ++ [[trueTerm]]

private def claimOf (clause : Clause) : Formula := (clauseFormula clause).getD (literal nilTerm)
private def fail (term : Term) : TraceRecord := .leaf ⟨⟨[], []⟩, term, term, true⟩ .fail
private def ground : TraceRecord := .ground ⟨⟨[], []⟩, target, trueTerm, true⟩ 2
private def firstTraces : List TraceRecord := [fail a, ground, fail b]
private def allTraces : List (List TraceRecord) :=
  [firstTraces, [fail c], [fail trueTerm], [fail c], [ground]]

private def ctx : Context :=
  {
    arities := Envelope.Source.fixedArities ++ [("F", 1)]
    definitions := [nDef]
    axioms := Envelope.Source.axiomGates ++ [tDef.equation, nDef.equation] ++
      ([before, forward, forward.reverse, [a], [b], [c], [trueTerm]].map claimOf)
    theorems := Envelope.Source.theoremGates ++ [literal c] }

private def primitive : Extras := .inherited (.inherited (.inherited (.inherited
  (.inherited (.inherited .none)))))
private def ax (f : Formula) : Core := .node .axiom f [] primitive
private def leaves (goals : Goals) : List Core := goals.map (ax ∘ claimOf)

private def skeleton (claim : Formula) (history : Skeleton) (children : List Core) : Core :=
  .node Envelope.localMethod claim children (.skeleton history)

private def input (worlds : List World) (core : Core) : Appeal :=
  ⟨"LEVEL11.PROOFP", core.claim, [], some ⟨[nDef, tDef], worlds, core⟩⟩

private def first (mode : FirstMode) (old current : Goals) (children : List Core) : Core :=
  skeleton (claimOf before)
    (.step current (.urewriteFirst selection mode) (.original old)) children

private def all (mode : AllMode) (claim : Formula) (old current : Goals) (children : List Core) : Core :=
  skeleton claim (.step current (.urewriteAll selection mode) (.original old)) children

private def expand (child : Core) : Core :=
  .node .expansion (.por (literal b) child.claim) [child] primitive

-- The obvious RHS is a middle literal of the complete forward residual.
-- The caller and envelope definitions each start with the opposite equation.
private def mixedFirst := input worlds (expand (first (.slow firstTraces)
  firstOld firstCurrent (leaves firstCurrent)))
#guard proofp ctx mixedFirst
#guard proofp ctx (input worlds (first .fast firstOld firstCurrent (leaves firstCurrent)))
#guard !(proofp ctx (input worlds.reverse (first .fast firstOld firstCurrent (leaves firstCurrent))))
#guard !(proofp ctx (input [] (first .fast firstOld firstCurrent (leaves firstCurrent))))
#guard !(proofp ctx (input worlds (first (.slow firstTraces.reverse)
  firstOld firstCurrent (leaves firstCurrent))))
#guard !(proofp ctx (input worlds (first .fast firstOld (forward.reverse :: tail)
  (leaves (forward.reverse :: tail)))))
#guard !(proofp ctx (input worlds (first .fast firstOld (forward :: tail.drop 1)
  (leaves (forward :: tail.drop 1)))))
#guard !(proofp ctx (input worlds (first .fast firstOld firstCurrent
  (ax (literal trueTerm) :: leaves tail))))
#guard !(proofp ctx (input worlds (first .fast firstOld firstCurrent (leaves firstCurrent).dropLast)))
#guard !(proofp ctx (input [{ selected with urwn := 0 }]
  (first .fast firstOld firstOld (leaves firstOld))))

-- The ALL matrix keeps both failed variable rows and the unchanged obvious
-- singleton. A later progressing row still has its own forward residual.
private def mixedAll := input worlds (all (.slow allTraces) (literal target)
  allOld allCurrent [ax (claimOf forward), .node .theorem (literal c) [] primitive,
    ax (literal trueTerm), ax (literal c), ax (literal trueTerm)])
#guard proofp ctx mixedAll
#guard proofp ctx (input worlds (all .fast (claimOf before) allOld allCurrent (leaves allCurrent)))
#guard !(proofp ctx (input worlds (all (.slow allTraces.dropLast) (claimOf before)
  allOld allCurrent (leaves allCurrent))))
#guard !(proofp ctx (input worlds (all (.slow (firstTraces :: [] :: allTraces.drop 2))
  (claimOf before) allOld allCurrent (leaves allCurrent))))
#guard !(proofp ctx (input worlds (all (.slow allTraces) (claimOf before)
  allOld allCurrent (leaves tail ++ [ax (claimOf forward), ax (literal trueTerm)]))))
#guard !(proofp ctx (input worlds (all .fast (literal c) tail tail (leaves tail))))
#guard !(proofp ctx (input worlds (all .fast (claimOf before) firstOld firstOld (leaves firstOld))))

private def x : Term := .var "X"
private def rule : Rule := ⟨"F-REDUCE", "OUTSIDE", [], "IFF", unary "F" x, x, [], []⟩
private def restricted : Rule := { rule with restrictions := [Level8.binary "+" (.quote (.nat 1073741823)) (.quote (.nat 1))] }
private def rules (r : Rule) : Theory := .node "F" .empty .empty [("OUTSIDE", [r])]
private def theoryWorld : World :=
  { selected with theories := [("DEFAULT", rules rule), ("DEFAULT", .empty)] }
private def theoryCtx : Context := { ctx with theorems := rule.formula :: ctx.theorems }
private def atA := unary "F" a
private def theoryCore (worldIndex : Nat) : Core :=
  skeleton (literal atA)
    (.step [[a]] (.urewriteFirst { selection with worldIndex } .fast) (.original [[atA]]))
    [ax (literal a)]

#guard proofp theoryCtx (input [theoryWorld] (theoryCore 5))
#guard !(proofp theoryCtx (input [{ theoryWorld with theories := theoryWorld.theories.reverse }]
  (theoryCore 5)))
#guard !(proofp theoryCtx (input [theoryWorld] (theoryCore 8)))
#guard !(proofp theoryCtx (input [{ theoryWorld with theories := [("DEFAULT", rules restricted)] }]
  (all .fast (claimOf before) [before, [atA]] [forward, [a]] (leaves [forward, [a]]))))

-- Two new tactics share one history, with an inherited Level 9 node
-- providing the last residual under an inherited Level 1 parent.
private def derivedResidual : Core :=
  .node Level9.Wrapper.localMethod (literal trueTerm) [ax (literal trueTerm)]
    (.inherited (.inherited (.urewrite ⟨[trueTerm], [trueTerm], "DEFAULT", 5⟩)))

private def jointHistory : Skeleton :=
  let first := Skeleton.step (forward :: tail ++ [[target]]) (.urewriteFirst selection (.slow firstTraces))
    (.original allOld)
  .step allCurrent (.urewriteAll selection .fast) first

private def joint := input worlds (expand (skeleton (literal target) jointHistory
  (leaves firstCurrent ++ [derivedResidual])))

#guard proofp ctx joint
#guard !(proofp ctx (input worlds (expand (skeleton (literal target) jointHistory
  (leaves firstCurrent ++ [ax (literal b)])))))

example (accepted : proofp ctx joint = true) : ∃ proof, Level1.level.Accepts ctx proof joint.claim :=
  check_witness (input := joint) (accepts_iff.mpr ⟨accepted, rfl⟩)

#print axioms Rewrite.Unconditional.first_witness
#print axioms Rewrite.Unconditional.all_witness
#print axioms Level9.Mixed.urewrite_witness
#print axioms Envelope.SourceContext.historyBridges
#print axioms Skeleton.history_witness
#print axioms check_witness
#print axioms check_sound

end Silmaril.Milawa.Level11.Mixed.UrewriteTests
