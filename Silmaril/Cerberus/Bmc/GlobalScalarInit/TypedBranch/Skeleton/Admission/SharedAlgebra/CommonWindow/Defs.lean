module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.OrderWindow.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.RfWindow.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.CommonWindow

open ExactRf.Semantics (Value evalWith)
open OrdinaryVerdicts OrdinaryVerdicts.Reverse
open GuardBinding.Semantics.Decision (wireName)

/-- The two missing address-denoting applications, not allocator min/max. -/
def addressLeaves (w : ReturnJoin.Valuation) : Algebra := fun op name sort args =>
  if op != "uninterpreted" || sort != ExactRf.addr then none else
  match args with
  | [] => if name == wireName PointerSupport.baseName then some (.address w.rf.pnvi.base) else none
  | [.event i] => if name == wireName "addr_max!158" && i < Branch.Rows then
      some (.address (w.rf.pnvi.location.maxIndex i)) else none
  | _ => none

/-- Only the raw location bit on a pair incident to inactive E4 changes.
The already built CAT relation denotations are not recomputed. -/
def location (w : ReturnJoin.Valuation) (x : Extension) (a b : V) : Bool :=
  if a == 4 || b == 4 then
    (SameLocation.rhs a.val b.val (x.read a) (x.read b)).eval w.rf.pnvi.location
  else x.loc a b

def apply (w : ReturnJoin.Valuation) (x : Extension) : Algebra :=
  merge (SharedAlgebra.apply w {x with loc := location w x}) (addressLeaves w)

def checkLocation (w : ReturnJoin.Valuation) (x : Extension) (a : Algebra) : Bool :=
  !x.active 4 && !w.rf.act 4 && (Cat.vertices Branch.Rows).all fun i =>
    (Cat.vertices Branch.Rows).all fun j =>
      a "uninterpreted" (wireName "same_loc!154") .bool [.event i.val,.event j.val] ==
        some (.bool (location w x i j))

/-- A new root with the local indices in its producing sidecar. -/
structure Entry where
  ast : MemoryAssertions.Capture
  generic : Nat
  localSlot : Nat
  term : Nat

def Entry.ordinal (r : Entry) : Nat := 176 + r.localSlot

def group (a : MemoryAssertions.Capture) (key : String) : List Entry :=
  ((a.groups.lookup key).getD []).map fun r => ⟨a, r.genericSlot, r.queueSlot, r.term⟩

def roots (src : Inputs) : List Entry :=
  group src.rf.ast "guard" ++ group src.rf.ast "type" ++ group src.pointer.ast "base" ++
    group src.pointer.ast "max" ++ group src.rf.ast "rval" ++ group src.write.ast "wval" ++
    src.location.entries.map (fun r => ⟨src.location.ast,r.genericSlot,r.queueSlot,r.term⟩)

def ordinals : List Nat := List.range' 394 24 ++ List.range' 424 42

/-- Enumerator supplies the queue occurrence. A typed referent, when
present, must also match the whole root; its identity is not an AST index. -/
def attached (s : Slice) (en : Enumerator.Capture) (it : Enumerator.Iteration) (r : Entry) : Bool :=
  en.memory.start == 176 && r.ast.functionKey == 484 && r.ast.queuePrefix == en.memory.queuePrefix &&
  r.generic < en.memory.common && r.localSlot == en.memory.queuePrefix + r.generic &&
  (atSlot s r.ordinal).any (fun q =>
    q.role == "memory" && q.within == r.localSlot && SameTerm s r.ast q.term r.term &&
    (en.slots[r.ordinal]?).any (fun slot =>
      slot.ordinal == r.ordinal && slot.role == q.role && slot.within == q.within &&
      it.beforeBlock[r.ordinal]? == some slot.root &&
      match en.typedRefs.find? (·.identity == slot.root) with
      | none => true
      | some ref => Projected.Wire.termsSame r.ast en.ast 56 r.term ref.term))

def readClasses (x : Extension) (m : MemoryAssertions.Capture) : Bool :=
  (Cat.vertices Branch.Rows).all fun i =>
    (m.rows.find? (·.aid == i.val)).any (fun r => r.read == x.read i)

def typedSources (shape : Branch.Shape) (m : MemoryAssertions.Capture) (src : Inputs) : Bool :=
  MemoryAssertions.tablesOk m && src.rf.ast == m && ExactRf.checkTrees src.rf &&
  PointerSupport.checked src.guard m src.location src.pointer &&
  WritePayload.checked shape m src.pointer.ast src.write && SameLocation.joins m src.location &&
  src.location.entries.all (fun p =>
    (SameLocation.formula src.location.ast 8 p.term).isSome &&
    decide (SameLocation.formula src.location.ast 8 p.term = SameLocation.expected m p))

/-- The prior root references are taken from the same typed slices as the
945-root chain. The original return is not counted as an assertion. -/
structure Prior where
  scalar : Slice
  ret : ReturnJoin.Slice
  tid : ClockJoint.Slice
  race : ClockJoint.Slice
  release : ClockJoint.Slice
  order : OrderWindow.Slices
  rf : ExactRf.Capture

def Prior.roots (p : Prior) : List JointWindow.Root :=
  (DecisionBinds.ordinals ++ StoreBinds.ordinals).filterMap (fun i =>
    (atSlot p.scalar i).map fun q => ⟨i,p.scalar.ast,q.term⟩) ++
  p.ret.slots.map (fun q => ⟨q.absolute,p.ret.ast,q.installed⟩) ++
  JointWindow.roots p.tid p.race p.release ++ OrderWindow.roots p.order ++
  (List.finRange 2).filterMap (fun r => (RfWindow.entry p.rf r).map fun q =>
    ⟨RfWindow.ordinal r,p.rf.ast,q.term⟩)

def Prior.ordinals : List Nat :=
  DecisionBinds.ordinals ++ StoreBinds.ordinals ++ [2,18] ++ List.range' 93 8 ++ [174,175] ++
    JointWindow.ordinals ++ OrderWindow.ordinals ++ RfWindow.ordinals

/-- Recheck truth of the exact prior roots under the candidate, rather
than demanding equality of the inactive location operands. -/
def replays (a : Algebra) (p : Prior) : Bool :=
  p.roots.all (fun r => evalWith a r.ast 56 r.term == some (.bool true)) &&
  evalWith a p.ret.ast 56 p.ret.original == some (.loadedInt (.specified 23))

def indexed (p : Prior) (src : Inputs) : Bool :=
  let old := p.roots.map JointWindow.Root.ordinal
  let new := (roots src).map Entry.ordinal
  old.isPerm Prior.ordinals && new.isPerm ordinals &&
    (old ++ new).length == 1011 && (old ++ new) == (old ++ new).eraseDups &&
    (old ++ new).all (· < 1315)

def check (w : ReturnJoin.Valuation) (x : Extension) (shape : Branch.Shape)
    (m : MemoryAssertions.Capture) (src : Inputs) (p : Prior) (en : Enumerator.Capture)
    (it : Enumerator.Iteration) : Bool :=
  let a := apply w x
  p.scalar.ast.functionKey == 484 && en.ast.functionKey == 484 && p.scalar.iteration == 0 &&
  it.ordinal == 0 && en.iterations[0]? == some it && unique p.scalar && Enumerator.check en &&
  typedSources shape m src && readClasses x m && indexed p src && checkLocation w x a && replays a p &&
  (roots src).all fun r => attached p.scalar en it r && evalWith a r.ast 56 r.term == some (.bool true)

structure Holds (a : Algebra) (src : Inputs) (p : Prior) (en : Enumerator.Capture) (it : Enumerator.Iteration) : Prop where
  inventory : indexed p src = true
  retained : ∀ r ∈ p.roots, evalWith a r.ast 56 r.term = some (.bool true)
  returned : evalWith a p.ret.ast 56 p.ret.original = some (.loadedInt (.specified 23))
  common : ∀ r ∈ roots src, attached p.scalar en it r = true ∧ evalWith a r.ast 56 r.term = some (.bool true)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.CommonWindow
