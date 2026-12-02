module

import Silmaril.Logic.Milawa.Level9.Mixed.Thms
import Silmaril.Logic.Milawa.Level9.Live.Thms
import Silmaril.Logic.Milawa.Level9.Forward.Thms
import Silmaril.Logic.Milawa.Level8.Mixed.Thms
meta import Silmaril.Logic.Milawa.Level9.Mixed.Defs

namespace Silmaril.Milawa.Level9.Mixed.Tests

open Level8 (literal truthTerm nilTerm)

private def a : Term := .var "A"
private def b : Term := .var "B"
private def target : Term := .call "F" (.cons truthTerm .nil)
private def equation : Definition := ⟨"F", ["X"], truthTerm⟩
private def world : World := { index := 1, urwn := 1, depth := 2, defs := [equation] }

private def goal := Formula.por (literal a) (.por (literal target) (literal b))
private def residual := Formula.por (literal a) (.por (literal truthTerm) (literal b))
private def reversed := Formula.por (literal b) (.por (literal truthTerm) (literal a))
private def extras : Wrapper.UrewriteExtras := ⟨[a, target, b], [a, truthTerm, b], "DEFAULT", 1⟩

private def ctx : Context :=
  { arities := [("NOT", 1), ("EQUAL", 2), ("IFF", 2), ("IF", 3), ("F", 1)]
    axioms := Wrapper.Source.axiomGates ++ [equation.equation, residual, reversed, literal truthTerm]
    theorems := Wrapper.Source.theoremGates }

private def leaf (f : Formula) : Core :=
  .node .axiom f [] (.inherited (.inherited (.inherited (.inherited .none))))

private def input (e : Wrapper.UrewriteExtras) (claim : Formula) (children : List Core) : Appeal :=
  ⟨"LEVEL9.PROOFP", claim, [],
    some ⟨[], [world], .node Wrapper.localMethod claim children (.urewrite e)⟩⟩

-- GROUND rewrites the middle position to T. The source guard still takes
-- exactly the whole forward clause and the builder consumes that proof.
#guard proofp ctx (input extras goal [leaf residual])
#guard !(proofp ctx (input extras goal [leaf reversed]))
#guard !(proofp ctx (input extras goal [leaf (literal truthTerm)]))
#guard !(proofp ctx (input extras goal []))
#guard !(proofp ctx (input extras goal [leaf residual, leaf residual]))
#guard !(proofp ctx (input { extras with result := [a, nilTerm, b] } goal [leaf residual]))
#guard proofp ctx
  (input { extras with original := [target], result := [truthTerm] } (literal target) [leaf (literal truthTerm)])

#guard
  let live := worldContext ctx [world] 1
  let child := Level1.Appeal.node .axiom residual [] .none
  ((Live.compute live [world] 1 "DEFAULT" extras.original).bind fun c =>
    c.build live extras.result child).any fun proof => proof.claim == goal && proof.checkTree ctx

private def quoted : Appeal :=
  input { extras with original := [truthTerm], result := [truthTerm] } (literal truthTerm) [leaf (literal truthTerm)]

#guard proofp ctx quoted

#print axioms Level8.CcStep.transport_residual
#print axioms Level8.Mixed.trace_facts_of_guard
#print axioms Level8.Mixed.literal_substitution_facts
#print axioms Forward.restore_checked
#print axioms Live.compute_spec
#print axioms Live.Computation.claimsGuard_iff
#print axioms Live.build_from_claims
#print axioms urewrite_witness
#print axioms check_witness
#print axioms check_sound

end Silmaril.Milawa.Level9.Mixed.Tests
