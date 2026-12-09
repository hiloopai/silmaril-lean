module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.CommonWindow.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.BindSupport

open ExactRf.Semantics (evalWith)

/-- Receipt-local BindLet slots; already joined decision and store slots
are deliberately absent. In particular slot 79 is the pointer alias,
not either allocator-bound clause. -/
def guardSlots : List Nat := List.range' 43 8 ++ List.range' 52 9 ++ [62,64,65,66]
def pointerSlots : List Nat := [6,63,79,80]
def ordinals : List Nat := (guardSlots ++ pointerSlots).map (93 + ·)

inductive Producer where
  | guard (c : GuardBinding.Clause)
  | pointer (p : PointerSupport.Producer)

def Producer.localSlot : Producer → Nat
  | .guard c => c.slot
  | .pointer p => p.slot

def Producer.ordinal (r : Producer) : Nat := 93 + r.localSlot

def producers (src : Inputs) : List Producer :=
  (src.guard.support.filter (fun q => guardSlots.contains q.slot)).map .guard ++
  (src.pointer.producers.filter (fun q => pointerSlots.contains q.slot)).map .pointer

/-- Match the entire queued typed guard form or pointer producer, not
merely its root ordinal, type, final bit, or constructed producer. -/
def matchesProducer (s : Slice) (src : Inputs) (q : Slot) : Producer → Bool
  | .guard c => guardForm s.ast 56 q.term == some c.queued
  | .pointer p => SameTerm s src.pointer.ast q.term p.queued

def attached (s : Slice) (src : Inputs) (en : Enumerator.Capture) (it : Enumerator.Iteration)
    (r : Producer) (q : Slot) : Bool :=
  q.index == r.ordinal && q.role == "bind-let" && q.within == r.localSlot && matchesProducer s src q r &&
  (en.slots[r.ordinal]?).any (fun slot => slot.ordinal == r.ordinal && slot.role == q.role &&
    slot.within == q.within && it.beforeBlock[r.ordinal]? == some slot.root &&
    match en.typedRefs.find? (·.identity == slot.root) with
    | none => true
    | some ref => Projected.Wire.termsSame s.ast en.ast 56 q.term ref.term)

/-- Deduplicating 99 requires the old return-prefix tree to match the
Admission tree of the new pointer producer, not only the ordinal. -/
def overlap (p : CommonWindow.Prior) : Bool :=
  (p.ret.slots.find? (·.absolute == 99)).any fun old =>
    (atSlot p.scalar 99).any (fun q => SameTerm p.scalar p.ret.ast q.term old.installed)

def previousOrdinals (src : Inputs) (p : CommonWindow.Prior) : List Nat :=
  p.roots.map OrdinaryVerdicts.Reverse.JointWindow.Root.ordinal ++
    (CommonWindow.roots src).map CommonWindow.Entry.ordinal

def combinedOrdinals (src : Inputs) (p : CommonWindow.Prior) : List Nat :=
  let previous := previousOrdinals src p
  -- Pointer producer 99 is already a return-prefix root.
  previous ++ ((producers src).map Producer.ordinal).filter (fun i => !previous.contains i)

def indexed (src : Inputs) (p : CommonWindow.Prior) : Bool :=
  let selected := (producers src).map Producer.ordinal
  let all := combinedOrdinals src p
  selected.isPerm ordinals && selected.filter (previousOrdinals src p).contains == [99] && overlap p &&
    all.length == 1035 && all == all.eraseDups && all.all (· < 1315)

variable {tc : TypedBranch.Capture} {o : Observations} {first : Nat}
  {u : Skeleton.Upstream} {es : List Skeleton.Emission}

/-- Reuse the guard and pointer source checks. Replay their newly attached
roots without changing any interpretation coordinate. -/
def check (k : Skeleton.Certificate tc o first u es) (m : MemoryAssertions.Capture)
    (a : Algebra) (src : Inputs) (p : CommonWindow.Prior) (en : Enumerator.Capture)
    (it : Enumerator.Iteration) : Bool :=
  (GuardBinding.link k src.guard).isSome && PointerSupport.checked src.guard m src.location src.pointer &&
  p.scalar.ast.functionKey == 484 && en.ast.functionKey == 484 && p.scalar.iteration == 0 &&
  it.ordinal == 0 && en.iterations[0]? == some it && unique p.scalar && Enumerator.check en &&
  indexed src p && (producers src).all fun r => (atSlot p.scalar r.ordinal).any fun q =>
    attached p.scalar src en it r q && evalWith a p.scalar.ast 56 q.term == some (.bool true)

structure Holds (a : Algebra) (src : Inputs) (p : CommonWindow.Prior) (en : Enumerator.Capture)
    (it : Enumerator.Iteration) : Prop where
  previous : CommonWindow.Holds a src p en it
  inventory : indexed src p = true
  added : ∀ r ∈ producers src, ∃ q, atSlot p.scalar r.ordinal = some q ∧
    attached p.scalar src en it r q = true ∧ evalWith a p.scalar.ast 56 q.term = some (.bool true)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.BindSupport
