module

import Silmaril.Logic.Milawa.ClauseRewrite.Live.Thms
import Silmaril.Logic.Milawa.Level10.Mixed.Thms
import Silmaril.Logic.Milawa.Level10.Live.Fast.Thms
meta import Silmaril.Logic.Milawa.Level10.Mixed.Defs
meta import Silmaril.Logic.Milawa.Level10.Live.Fast.Defs

namespace Silmaril.Milawa.Level10.Live.GroundBoundaryTests

open Level8 (literal truthTerm)
open Level10.Mixed
open ClauseRewrite.Live (Control)

private def top : Nat := 1073741823
private def sum (a b : Nat) : Term := Level8.binary "+" (.quote (.nat a)) (.quote (.nat b))
private def over := sum top 1
private def under := sum (top - 1) 1
private def world : World := { index := 1, depth := 1 }
private def ctx : Context :=
  { arities := [("NOT", 1), ("IF", 3), ("EQUAL", 2), ("IFF", 2), ("+", 2)]
    axioms := Wrapper.Source.axiomGates ++ [literal over, literal under]
    theorems := Wrapper.Source.theoremGates }

private def leaf (f : Formula) : Core :=
  .node .axiom f [] (.inherited (.inherited (.inherited (.inherited (.inherited .none)))))
private def plan (term : Term) (prime : List Term) : Live.Plan := ⟨⟨[term], prime, "DEFAULT", []⟩, none⟩
private def input (term : Term) (prime : List Term) (children : List Core) : Appeal :=
  ⟨"LEVEL10.PROOFP", literal term, [], some ⟨[], [world],
    .node Wrapper.localMethod (literal term) children (.crewrite ⟨1, plan term prime⟩)⟩⟩
private def ctrl := Control.fromWorld ctx world "DEFAULT"

#guard worldsOk ctx [world]
#guard Live.Fast.sweep ctrl [under] [] [] == some ⟨true, [], []⟩
#guard proofp ctx (input under [] [])
#guard !(proofp ctx (input under [under] [leaf (literal under)]))
#guard Live.Fast.sweep ctrl [over] [] [] == some ⟨false, [over], []⟩
#guard proofp ctx (input over [over] [leaf (literal over)])
#guard !(proofp ctx (input over [] []))
#guard
  let proof := Level1.Appeal.node .axiom (literal over) [] .none
  (Live.build ctx [world] 1 (plan over [over]) (literal over) [proof]).any
    (fun witness => witness.claim == literal over && witness.checkTree ctx)

-- The source logical body returns the sum after the hard-error form.
example : Level8.Ground.resultTerm true (.nat (top + 1)) = truthTerm := by decide +kernel

#print axioms ClauseRewrite.Live.tryGround_quoted_add

end Silmaril.Milawa.Level10.Live.GroundBoundaryTests
