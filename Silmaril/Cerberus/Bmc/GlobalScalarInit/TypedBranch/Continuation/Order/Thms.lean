module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.Order.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.ContinuationOrder

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.Order

open Preexec

/-- The replay checks the ordered child-list reads, not just the set of
endpoints. Distinct leaf IDs rule out interfering sibling writes. -/
theorem Tree.replay_iff (t : Tree) (cache : Cache) (out : Plan) :
    t.replay cache = some out ↔
      out = t.plan ∧ t.plan.ids.Nodup ∧ ∀ x ∈ t.plan.reads, cache x.1 = some x.2 := by
  dsimp only [Tree.replay]
  split <;> rename_i h
  · exact ⟨fun e => ⟨(Option.some.inj e).symm,h⟩, fun w => congrArg some w.1.symm⟩
  · exact ⟨(fun e => nomatch e), fun w => False.elim (h w.2)⟩

/-- Looking up the effective polarity after the subtree's positive writes
and filtering its child UID list gives exactly the weak-sequence sources,
in their original list order. -/
theorem Tree.effective (t : Tree) (nd : t.plan.ids.Nodup) :
    t.plan.ids.filter (fun i => t.positiveWrites.contains i) = t.plan.positive :=
  effectiveProof t nd

/-- A disjoint sibling's writes cannot change any entry that this child
reads. This applies to postorder siblings when the root IDs are unique. -/
theorem Tree.writes_subset (t : Tree) (i : ActionId) (h : i ∈ t.positiveWrites) : i ∈ t.plan.ids :=
  (sublistProof t).subset ((writesProof t i).mpr h)

/-- Strong sequencing adds every left ID as a source and makes every one
positive for enclosing weak sequences. It does not change the leaf syntax. -/
theorem Tree.strong_order (l r : Tree) (lu ru : Nat) :
    (Tree.seq .strong lu ru l r).plan.po = cartesian l.plan.ids r.plan.ids ++ l.plan.po ++ r.plan.po ∧
    (Tree.seq .strong lu ru l r).plan.positive = l.plan.ids ++ r.plan.positive := ⟨rfl,rfl⟩

/-- Weak sequencing uses effective (not necessarily source-syntax) polarity. -/
theorem Tree.weak_order (l r : Tree) (lu ru : Nat) (nd : l.plan.ids.Nodup) :
    (Tree.seq .weak lu ru l r).plan.po =
      cartesian (l.plan.ids.filter (fun i => l.positiveWrites.contains i)) r.plan.ids ++ l.plan.po ++ r.plan.po := by
  rw [l.effective nd]; rfl

/-- Every candidate has both endpoints among the tree's static emissions,
independently of activity and of the final map. -/
theorem Tree.plan_endpoints (t : Tree) {a b : ActionId} (h : (a,b) ∈ t.plan.po) :
    a ∈ t.plan.ids ∧ b ∈ t.plan.ids := planEndpointsProof t a b h

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.Order
