module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.Check.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ReturnJoin.Prefix.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.StoreBinds

/-- The six queued producer clauses of each ordinary store; the inactive
store's clauses, including its guarded pointer/payload conjunction, remain. -/
def ordinals : List Nat := WritePayload.stores.flatMap fun s => s.slots.map (93 + ·)

def eval (w : ReturnJoin.Valuation) (s : Slice) :=
  ExactRf.Semantics.evalWith (ReturnJoin.apply w) s.ast 56

/-- Attach the complete, typed simplified producer tree to its actual
BindLet occurrence. Term-table indices are local to each receipt. -/
def attached (s : Slice) (e : Enumerator.Capture) (it : Enumerator.Iteration)
    (c : WritePayload.Capture) (p : WritePayload.Producer) (q : Slot) : Bool :=
  q.index == 93 + p.slot && q.role == "bind-let" && q.within == p.slot &&
  (e.slots[q.index]?).any (fun r => r.ordinal == q.index && r.role == q.role && r.within == q.within &&
    it.beforeBlock[q.index]? == some r.root) && SameTerm s c.ast q.term p.queued

def check (w : ReturnJoin.Valuation) (s : Slice) (e : Enumerator.Capture) (it : Enumerator.Iteration)
    (c : WritePayload.Capture) : Bool :=
  s.ast.functionKey == 484 && e.ast.functionKey == 484 && c.ast.functionKey == 484 &&
  s.iteration == 0 && it.ordinal == 0 && MemoryAssertions.tablesOk s.ast &&
  ((s.slots.filter fun q => ordinals.contains q.index).map Slot.index).isPerm ordinals &&
  (c.producers.map fun p => 93 + p.slot).isPerm ordinals &&
  c.producers.all fun p => (atSlot s (93 + p.slot)).any fun q =>
    attached s e it c p q && eval w s q.term == some (.bool true)

/-- Truth of the actual installed roots, not of the projected store values. -/
def Holds (w : ReturnJoin.Valuation) (s : Slice) (e : Enumerator.Capture) (it : Enumerator.Iteration)
    (c : WritePayload.Capture) : Prop :=
  (c.producers.map fun p => 93 + p.slot).isPerm ordinals = true ∧
  ∀ p ∈ c.producers, ∃ q, atSlot s (93 + p.slot) = some q ∧
    attached s e it c p q = true ∧ eval w s q.term = some (.bool true)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.StoreBinds
