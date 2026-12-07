module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Parent1281

open Silmaril.Logic.Smt (SE)

structure Linked (r : Scoped.Result) where
  pointer : SE
  aliased : SE
  allocated : SE
  binding : meaning r.packet.nodes 633 = some (eqTerm pnviSort pointer allocated)
  aliasBinding : meaning r.packet.nodes 634 = some (eqTerm pnviSort aliased pointer)
  slot172 : Asserted.sourceRef r.packet (.slot 172) = some 633
  slot173 : Asserted.sourceRef r.packet (.slot 173) = some 634
  support : r.sources = [.slot 172,.slot 173] ∨ r.sources = [.slot 173,.slot 172]
  conclusion : meaning r.terms r.ref = some (notTerm (eqTerm pnviSort pnviNullTerm aliased))

/-- Select the exact bounded endpoint after scoped replay. Evidence about
its support comes from `r.sources`, never from a replacement input list. -/
def link (r : Scoped.Result) : Option (Linked r) := do
  guard (r.goal == 1281)
  let q ← equality r.packet.nodes 633
  let a ← equality r.packet.nodes 634
  let goal ← r.terms[r.ref]?
  let [negated] := goal.kids | none
  let e ← equality r.terms negated
  guard (q.leftRef == 631 && q.rightRef == 632 && a.leftRef == 294 && a.rightRef == q.leftRef &&
    e.rightRef == a.leftRef)
  if h : meaning r.packet.nodes 633 = some (eqTerm pnviSort q.left q.right) ∧
      meaning r.packet.nodes 634 = some (eqTerm pnviSort a.left q.left) ∧
      Asserted.sourceRef r.packet (.slot 172) = some 633 ∧
      Asserted.sourceRef r.packet (.slot 173) = some 634 ∧
      (r.sources = [.slot 172,.slot 173] ∨ r.sources = [.slot 173,.slot 172]) ∧
      meaning r.terms r.ref = some (notTerm (eqTerm pnviSort pnviNullTerm a.left)) then
    some ⟨q.left,a.left,q.right,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩
  else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Parent1281
