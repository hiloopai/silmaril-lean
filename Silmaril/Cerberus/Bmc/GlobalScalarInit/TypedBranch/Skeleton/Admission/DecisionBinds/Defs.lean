module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.StoreBinds.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.DecisionBinds

open GuardBinding.Semantics.Decision (queuedAt)

def ordinals : List Nat := [132,134,135]

/-- Select the queued, not constructed, guard terms by original BindLet slot.
The separate root at 133 is not in this guard slice. -/
def queued (g : GuardBinding.Capture) : Nat → Option Silmaril.Logic.Smt.SE
  | 132 => queuedAt g 39
  | 134 => queuedAt g 41
  | 135 => if g.decision.slot == 42 then some g.decision.queued else none
  | _ => none

def attached (s : Slice) (e : Enumerator.Capture) (it : Enumerator.Iteration)
    (g : GuardBinding.Capture) (i : Nat) (q : Slot) : Bool :=
  q.index == i && q.role == "bind-let" && q.within == i - 93 &&
  (e.slots[i]?).any (fun r => r.ordinal == i && r.role == q.role && r.within == q.within &&
    it.beforeBlock[i]? == some r.root) &&
  (queued g i).any (fun t => guardForm s.ast 56 q.term == some t)

def check (w : ReturnJoin.Valuation) (s : Slice) (e : Enumerator.Capture)
    (it : Enumerator.Iteration) (g : GuardBinding.Capture) : Bool :=
  g.functionKey.2 == 484 && s.ast.functionKey == g.functionKey.2 && e.ast.functionKey == g.functionKey.2 &&
  s.iteration == 0 && it.ordinal == 0 && MemoryAssertions.tablesOk s.ast &&
  ((s.slots.filter fun q => ordinals.contains q.index).map Slot.index).isPerm ordinals &&
  ordinals.all fun i => (atSlot s i).any fun q =>
    attached s e it g i q && StoreBinds.eval w s q.term == some (.bool true)

def Holds (w : ReturnJoin.Valuation) (s : Slice) (e : Enumerator.Capture)
    (it : Enumerator.Iteration) (g : GuardBinding.Capture) : Prop :=
  ∀ i ∈ ordinals, ∃ q, atSlot s i = some q ∧
    attached s e it g i q = true ∧ StoreBinds.eval w s q.term = some (.bool true)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.DecisionBinds
