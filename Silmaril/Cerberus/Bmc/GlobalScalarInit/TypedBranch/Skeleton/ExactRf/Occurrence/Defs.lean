module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.Semantics.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf

open GuardBinding.Semantics.Decision (wireName)

/-- Inputs to the installed guard-load value equation, independently of the
Common AST, row operand references, and assertion root indices. -/
structure GuardRval where
  aid : Nat
  ssa : String

abbrev GuardRval.slot : Nat := 246

def GuardRval.event (p : GuardRval) : Tree := ctor ExactRf.event (PointerSupport.eventName p.aid)
def GuardRval.value (p : GuardRval) : Tree := ua vint p.ssa
/-- Integer `Loaded.mk_expr` applied to the already allocated load operand. -/
def scalarRvalRoot (eventOperand valueOperand : Tree) : Tree :=
  eq (rval eventOperand) (ctor loaded "loaded_ty_base" [ctor base "base_loaded_int" [valueOperand]])

def GuardRval.root (p : GuardRval) : Tree := scalarRvalRoot p.event p.value

variable {tc : TypedBranch.Capture} {o : Observations} {first : Nat} {u : Upstream}
  {es : List Emission} {k : Certificate tc o first u es} {g : GuardBinding.Capture}

/-- `guardId` links the typed guard occurrence through the emitted action
inventory; `guardLoad` is its operand from the linked guard slice. Decode the
operand, not a Common assertion or a fixed SSA-name table. The slot is the
installed six-row layout, not a general rule for queue numbering. -/
def guardRval (l : GuardBinding.Linked k g) : Option GuardRval := do
  let .list [.atom "const", .atom encoding, sort] := l.guardLoad | none
  if GuardBinding.parseSort sort != some .loadedInt then none else
    let ssa ← String.fromUTF8? (ByteArray.mk (← GuardBinding.hex encoding).toArray)
    if wireName ssa == encoding then some ⟨l.guardLoadId,ssa⟩ else none

/-- Attach the predicted Event, SSA and root to the actual row and installed
Common slot. No asserted truth or upstream generation is certified. -/
structure GuardRvalAttachment (l : GuardBinding.Linked k g) (c : Capture) where
  expected : GuardRval
  produced : guardRval l = some expected
  row : MemoryAssertions.Row
  assertion : MemoryAssertions.Assertion
  rowAt : c.ast.rows.find? (fun r => r.aid == expected.aid) = some row
  assertionAt : (c.ast.groups.lookup "rval").bind
    (fun xs => xs.find? (fun a => a.aid == expected.aid)) = some assertion
  rowRead : row.read = true
  eventOperand : matchesTree c.ast 40 row.event expected.event = true
  ssaOperand : matchesTree c.ast 40 row.value expected.value = true
  genericSlot : assertion.genericSlot = GuardRval.slot
  inCommon : GuardRval.slot < c.ast.commonCount
  queueSlot : assertion.queueSlot = c.ast.queuePrefix + GuardRval.slot
  root : matchesTree c.ast 40 assertion.term expected.root = true

def attachGuardRval (l : GuardBinding.Linked k g) (c : Capture) : Option (GuardRvalAttachment l c) := do
  let ⟨p,hp⟩ ← (guardRval l).attach
  let ⟨row,hr⟩ ← (c.ast.rows.find? (fun r => r.aid == p.aid)).attach
  let ⟨a,ha⟩ ← ((c.ast.groups.lookup "rval").bind (fun xs => xs.find? (fun a => a.aid == p.aid))).attach
  if h : row.read = true ∧ matchesTree c.ast 40 row.event p.event = true ∧
      matchesTree c.ast 40 row.value p.value = true ∧ a.genericSlot = GuardRval.slot ∧
      GuardRval.slot < c.ast.commonCount ∧ a.queueSlot = c.ast.queuePrefix + GuardRval.slot ∧
      matchesTree c.ast 40 a.term p.root = true then
    some ⟨p,hp,row,a,hr,ha,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩
  else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf
