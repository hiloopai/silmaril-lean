module

import Silmaril.Logic.Milawa.ClauseRewrite.Live.Thms
import Silmaril.Logic.Milawa.Level10.Mixed.Thms
import Silmaril.Logic.Milawa.Level10.Live.Fast.Thms
meta import Silmaril.Logic.Milawa.Level10.Mixed.Defs
meta import Silmaril.Logic.Milawa.Level10.Live.Fast.Defs

namespace Silmaril.Milawa.Level10.Live.BoundedForceTests

open Level8 (literal)
open Level10.Mixed
open ClauseRewrite.Live (Control forceTrace)

private def a : Term := .var "A"
private def x : Term := .var "X"
private def unary (name : String) (arg : Term) : Term := .call name (.cons arg .nil)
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

private def original := binary "W" (unary "H" a) (unary "G" a)
private def cached := binary "W" (unary "K" a) (unary "K" a)
private def uncached := binary "W" (unary "K" a) a
private def forced := (forceTrace ⟨[], []⟩ a).formula
private def ctx : Context :=
  { arities := [("NOT", 1), ("IF", 3), ("EQUAL", 2), ("IFF", 2), ("G", 1), ("H", 1), ("K", 1), ("W", 2)]
    axioms := Wrapper.Source.axiomGates ++ [literal cached, literal uncached, forced]
    theorems := [h.formula, g.formula, k.formula] ++ Wrapper.Source.theoremGates }

private def leaf (f : Formula) : Core :=
  .node .axiom f [] (.inherited (.inherited (.inherited (.inherited (.inherited .none)))))
private def plan (rhs : Term) : Live.Plan := ⟨⟨[original], [rhs], "DEFAULT", [forced]⟩, none⟩
private def input (rhs : Term) : Appeal :=
  ⟨"LEVEL10.PROOFP", literal original, [], some ⟨[], [world],
    .node Wrapper.localMethod (literal original) [leaf (literal rhs), leaf forced]
      (.crewrite ⟨1, plan rhs⟩)⟩⟩

-- The first argument reaches the capped forced hypothesis, then G at
-- limit zero. Its nonconstant result must not be cached. The second G
-- runs at limit one and can continue from K(A) to A.
#guard worldsOk ctx [world]
#guard Live.Fast.sweep (Control.fromWorld ctx world "DEFAULT") [original] [] [] ==
  some ⟨false, [uncached], [forced]⟩
#guard proofp ctx (input uncached)
#guard !(proofp ctx (input cached))
#guard
  let proofs := [literal uncached, forced].map fun f => Level1.Appeal.node .axiom f [] .none
  (Live.build ctx [world] 1 (plan uncached) (literal original) proofs).any
    (fun proof => proof.claim == literal original && proof.checkTree ctx)

#print axioms ClauseRewrite.Live.finishBackchain_forced
#print axioms ClauseRewrite.Live.finishBackchain_preserves_block
#print axioms ClauseRewrite.Live.finishBackchain_success
#print axioms ClauseRewrite.Live.finishBackchain_miss

end Silmaril.Milawa.Level10.Live.BoundedForceTests
