module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.ProjectedGuard.Thms
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.Occurrence.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission

variable {tc : TypedBranch.Capture} {o : Observations} {first : Nat} {u : Upstream}
  {es : List Emission} {k : Certificate tc o first u es} {d : Dependencies.Capture}
  {i : Inputs}

/-- The structural attachments for this installed six-row reader. These are
checked against the supplied captures, not produced by running the emitter. -/
structure ReaderLinks (s : Dependencies.StaticActivity k d i.guard) (m : MemoryAssertions.Capture) where
  target : TargetBounds.Linked s m i.bounds
  pointer : PointerSupport.Semantics.Attributed s m i.location i.pointer
  write : WritePayload.Semantics.Attributed k.shape m i.pointer i.write
  exactLink : ExactRf.Linked s m i.rf
  rf : ExactRf.Semantics.Attributed exactLink
  guardRval : ExactRf.GuardRvalAttachment s.link i.rf
  cat : CatSource.Linked exactLink i.cat
  ret : ReturnJoin.Core i.ret
  guardLoad : Projected.ReadBinding i.graph 0
  resultLoad : Projected.ReadBinding i.graph 1
  compare : k.shape.body.compare = 17

/-- Reuse the existing structural checks and bind the actual load terms in the
same graph later consumed by admission. -/
def linkReader (s : Dependencies.StaticActivity k d i.guard) (m : MemoryAssertions.Capture) :
    Option (ReaderLinks s m) := do
  if compare : k.shape.body.compare = 17 then
    let target ← TargetBounds.link s m i.bounds
    let location ← SameLocation.link target i.location
    let pointer ← PointerSupport.Semantics.attach s location i.pointer
    let write ← WritePayload.link pointer i.write >>= WritePayload.Semantics.attach
    let l ← ExactRf.link s m i.rf
    let rf ← ExactRf.Semantics.attach l
    let guardRval ← ExactRf.attachGuardRval s.link i.rf
    let cat ← CatSource.link l i.cat
    let ret ← ReturnJoin.core i.ret
    let g ← Projected.bindRead i.graph 0
    let r ← Projected.bindRead i.graph 1
    return ⟨target,pointer,write,l,rf,guardRval,cat,ret,g,r,compare⟩
  else none

open ExactRf.Semantics in
/-- Both projected loads, the selected arm guard terms and the original
return evaluated in one admitted valuation. -/
structure ReaderResult {s : Dependencies.StaticActivity k d i.guard} {m : MemoryAssertions.Capture}
    (l : ReaderLinks s m) (t : Table) : Prop where
  selected : CatSource.Semantics.Selected t.valuation
  guardRead : eval t.valuation.rf i.graph.ast 40 l.guardLoad.primitive.term = some (.loadedInt (.specified 17))
  resultRead : eval t.valuation.rf i.graph.ast 40 l.resultLoad.primitive.term = some (.loadedInt (.specified 23))
  arms : ∃ yes : Projected.EventGuardBinding i.graph 3, ∃ no : Projected.EventGuardBinding i.graph 4,
    eval t.valuation.rf i.graph.ast 40 yes.source.guardTerm = some (.bool true) ∧
    eval t.valuation.rf i.graph.ast 40 no.source.guardTerm = some (.bool false)
  returned : ReturnJoin.eval t.valuation i.ret i.ret.original = some (.loadedInt (.specified 23))

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission
