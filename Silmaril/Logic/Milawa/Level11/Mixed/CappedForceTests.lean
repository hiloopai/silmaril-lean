module

import Silmaril.Logic.Milawa.Level11.Mixed.Thms
import Silmaril.Logic.Milawa.Level11.Waterfall.Thms
import Silmaril.Logic.Milawa.Level11.Rewrite.Conditional.TacticPlan.Thms
import Silmaril.Logic.Milawa.Level10.Live.Fast.Thms
import Silmaril.Logic.Milawa.ClauseRewrite.Live.Thms
meta import Silmaril.Logic.Milawa.Level11.Mixed.Defs

namespace Silmaril.Milawa.Level11.Mixed.CappedForceTests

open ClauseRewrite.Live (Control StepRecord forceTrace)

private def a : Term := .var "A"
private def x : Term := .var "X"
private def h : Rule := ⟨"H-TO-G", "OUTSIDE", [⟨x, .weak, true, 0⟩], "EQUAL",
  unary "H" x, unary "G" x, [], []⟩
private def g : Rule := ⟨"G-TO-K", "INSIDE", [], "EQUAL", unary "G" x, unary "K" x, [], []⟩
private def k : Rule := ⟨"K-TO-X", "INSIDE", [], "EQUAL", unary "K" x, x, [], []⟩
private def world : World :=
  { index := 1
    blimit := 1
    rlimit := 1
    forcingp := true
    theories := [("DEFAULT", .node "H"
      (.node "G" .empty .empty [("INSIDE", [g])])
      (.node "K" .empty .empty [("INSIDE", [k])])
      [("OUTSIDE", [h])])] }

private def original := call2 "W" (unary "H" a) (unary "G" a)
private def cached := call2 "W" (unary "K" a) (unary "K" a)
private def corrected := call2 "W" (unary "K" a) a
private def forced := (forceTrace ⟨[], []⟩ a).formula
private def forcedChild := Rewrite.forcedClause forced

private def ctx : Context :=
  { arities := Envelope.Source.fixedArities ++ [("G", 1), ("H", 1), ("K", 1), ("W", 2)]
    axioms := Envelope.Source.axiomGates ++ [literal cached, literal corrected,
      (clauseFormula forcedChild).getD (literal nilTerm)]
    theorems := Envelope.Source.theoremGates ++ [h.formula, g.formula, k.formula] }

private def leaf (f : Formula) : Core :=
  .node .axiom f [] (.inherited (.inherited (.inherited (.inherited (.inherited (.inherited .none))))))

private def children (rhs : Term) : List Core :=
  [leaf (literal rhs), leaf ((clauseFormula forcedChild).getD (literal nilTerm))]

private def plan (rhs : Term) : Level10.Live.Plan := ⟨⟨[original], [rhs], "DEFAULT", [forced]⟩, none⟩

private def appeal (tactic : Tactic) (rhs : Term) (proofs : List Core) : Appeal :=
  let trace := Skeleton.step ([rhs] :: [forcedChild]) tactic (.original [[original]])
  ⟨"LEVEL11.PROOFP", literal original, [], some ⟨[], [world],
    .node Envelope.localMethod (literal original) proofs (.skeleton trace)⟩⟩

-- The first H forces at the capped budget. Its nonconstant result must
-- remain absent from the cache so the second G can rewrite through K to A.
#guard worldsOk ctx [world]
#guard Level10.Live.Fast.sweep (Control.fromWorld ctx world "DEFAULT") [original] [] [] ==
  some ⟨false, [corrected], [forced]⟩
#guard proofp ctx (appeal (.crewriteFirst 1 (.live (plan corrected))) corrected (children corrected))
#guard !(proofp ctx (appeal (.crewriteFirst 1 (.live (plan cached))) cached (children cached)))

private def slowPlan (rhs : Term) : Option Level10.Live.Plan := do
  let batch ← Level10.Live.compute ctx [world] 1 (plan rhs)
  let stored ← (batch.first :: batch.rest).mapM StepRecord.ofStep
  return { plan rhs with record := some stored }

private def waterfall (tag : String) (fast : Bool) (p : Level10.Live.Plan) (rhs : Term) : Tactic :=
  let children := Waterfall.Forest.cons (Waterfall.stop [rhs])
    (.cons (Waterfall.stop forcedChild) .nil)
  let records := Waterfall.Forest.cons (.crewrite p children) .nil
  .waterfall ⟨records, "DEFAULT", .cons (.symbol tag) .nil, 1, 1, true, fast⟩

#guard Rewrite.Conditional.TacticPlan.make ctx [world] 1 "DEFAULT" true [original] ==
  some (.live (plan corrected))
#guard (slowPlan corrected).any fun p =>
  Rewrite.Conditional.TacticPlan.make ctx [world] 1 "DEFAULT" false [original] == some (.live p) &&
    proofp ctx (appeal (waterfall "CREWRITE" false p corrected) corrected (children corrected))
#guard proofp ctx (appeal (waterfall "CREWRITE-ONCE" true (plan corrected) corrected)
  corrected (children corrected))
#guard !(proofp ctx (appeal (waterfall "CREWRITE-ONCE" true (plan cached) cached)
  cached (children cached)))
#guard !(proofp ctx (appeal (waterfall "CREWRITE-ONCE" true (plan corrected) corrected)
  corrected (children corrected).reverse))

example
    (accepted : proofp ctx (appeal (waterfall "CREWRITE-ONCE" true (plan corrected) corrected)
      corrected (children corrected)) = true) :
    ∃ proof, Level1.level.Accepts ctx proof (literal original) :=
  check_witness (input := appeal (waterfall "CREWRITE-ONCE" true (plan corrected) corrected)
    corrected (children corrected)) (accepts_iff.mpr ⟨accepted, rfl⟩)

#print axioms ClauseRewrite.Live.finishBackchain_preserves_block
#print axioms check_witness

end Silmaril.Milawa.Level11.Mixed.CappedForceTests
