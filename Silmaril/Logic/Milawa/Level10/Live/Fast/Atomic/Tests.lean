module

import Silmaril.Logic.Milawa.Level10.Live.Fast.Atomic.Thms
import Silmaril.Logic.Milawa.Level10.Live.Fast.Thms
import Silmaril.Logic.Milawa.Level10.Mixed.Thms
meta import Silmaril.Logic.Milawa.Level10.Live.Fast.Atomic.Defs
meta import Silmaril.Logic.Milawa.Level10.Mixed.Defs

namespace Silmaril.Milawa.Level10.Live.Fast.Atomic.Tests

open ClauseRewrite.Live (Assumptions Control)
open Level8 (literal nilTerm notTerm truthTerm)
open Level10.Mixed

private def x : Term := .var "X"
private def y : Term := .var "Y"
private def late : Term := .call "F" .nil
private def world : World := { index := 1, depth := 1 }
private def ctx : Context :=
  { arities := [("NOT", 1), ("IF", 3), ("EQUAL", 2), ("IFF", 2), ("F", 0)]
    axioms := Wrapper.Source.axiomGates
    theorems := Wrapper.Source.theoremGates }

private def ctrl := Control.fromWorld ctx world "DEFAULT"

private def openSummary : Summary := ⟨false, [y, nilTerm, x], []⟩
#guard Atomic.sweep ctrl [x, nilTerm, y] [] [] == some openSummary
#guard (Atomic.sweep ctrl [late, truthTerm] [] []).isNone

-- The selected relation row rewrites X to NIL. EQUAL sees no matching row.
private def assumption := notTerm (Level8.binary "IFF" nilTerm x)
private def assumptionWorld := { world with assmDirectp := true }
private def assumptionCtrl := Control.fromWorld ctx assumptionWorld "DEFAULT"
#guard takeStep assumptionCtrl x ⟨[assumption], []⟩ == some (.rewrite nilTerm [])
#guard
  ((Assumptions.fromBox assumptionWorld ⟨[assumption], []⟩).bind fun assms =>
    rewrite assumptionCtrl assms x false) == some (.rewrite x [])

-- Closing on a quote leaves the incoming force vector ordered and never
-- touches the later unsupported call.
private def original : List Term := [x, .quote (.nat 7), late]
private def closed : Summary := ⟨true, [], []⟩
private def forces : List Formula := [literal y, literal x, literal y]
#guard Atomic.sweep ctrl original [] forces == some { closed with forced := forces }

private theorem closed_computed : Atomic.sweep ctrl original [] [] = some closed := by decide +kernel

example : Fast.sweep ctrl original [] [] = some closed := sweep_eq closed_computed

private def goal : Formula := (Level8.clause original).getD (literal x)
private def plan : Live.Plan := ⟨⟨original, [], "DEFAULT", []⟩, none⟩
private def input : Appeal :=
  ⟨"LEVEL10.PROOFP", goal, [], some ⟨[], [world],
    .node Wrapper.localMethod goal [] (.crewrite ⟨1, plan⟩)⟩⟩

#guard proofp ctx input
#guard (Live.build ctx [world] 1 plan goal []).any
  (fun witness => witness.claim == goal && witness.checkTree ctx)

private def contradiction := notTerm (Level8.binary "IFF" nilTerm truthTerm)
#guard takeStep assumptionCtrl late ⟨[contradiction], []⟩ == some .contradiction

#print axioms Atomic.lookup_ofSlow
#print axioms Atomic.takeStep_image
#print axioms Atomic.sweep_eq
#print axioms closed_computed

end Silmaril.Milawa.Level10.Live.Fast.Atomic.Tests
