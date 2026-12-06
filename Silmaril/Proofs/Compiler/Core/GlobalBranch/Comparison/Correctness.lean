module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Comparison.Defs
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Operational.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.Semantics.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PointerSupport.Semantics.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.WritePayload.Semantics.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Initialized

open Core Core.Dynamics Skeleton
open PointerSupport.Semantics (active observedActive)

variable {c : Capture} {file : Program} {seed : Mem.Concrete.State} {base : Env}
  {p : Prepared c file seed base} {u : Upstream} {es : List Emission}
  {d : Dependencies.Capture} {m : MemoryAssertions.Capture}

private theorem body_eq (k : p.Skeleton u es) : k.shape.body = c.reader.body p.first := by
  have h := k.prepared
  unfold Capture.prepare at h
  cases hg : project c.projection.file c.projection.converter (SlotRun.observations p.slot p.createId p.storeId) with
  | none => simp [hg] at h
  | some g =>
    rw [hg] at h
    change Branch.prepare g (c.reader.body p.first) = some k.shape at h
    unfold Branch.prepare at h
    split at h
    · exact (congrArg Branch.Shape.body (Option.some.inj h)).symm
    · simp at h

theorem compareProof (labels : Labels) (k : p.Skeleton u es) (pin : p.pin = true)
    (roles : p.roles k.bindings = true) (a : Admission.Slice) (e : Enumerator.Capture)
    (it : Enumerator.Iteration) (i : Admission.Inputs) (t : Admission.Table)
    (ok : Admission.check a e it i = some t) (graph : p.graphCheck k i.cat d i.graph = true)
    {s : Dependencies.StaticActivity k d i.guard} {l : ExactRf.Linked s m i.rf}
    (cat : CatSource.Linked l i.cat) (rf : ExactRf.Semantics.Attributed l)
    (ptr : PointerSupport.Semantics.Attributed s m i.location i.pointer)
    (write : WritePayload.Semantics.Attributed k.shape m i.pointer i.write)
    (target : TargetBounds.Linked s m i.bounds) (core : ReturnJoin.Core i.ret) :
    Comparison p labels k.bindings i.graph t i.ret := by
  simp only [Prepared.pin, Bool.and_eq_true, beq_iff_eq] at pin
  rcases pin with ⟨⟨old, cmp⟩, arm⟩
  have cmp' : k.shape.body.compare = 17 := by rw [body_eq k]; exact cmp
  obtain ⟨sel, ret⟩ := Admission.sourceAndReturn a e it i t ok cat rf ptr write target cmp' core
  obtain ⟨⟨_, setup, pnvi, _, wr, rfs, _, _⟩, modelGraph, _⟩ := Admission.sound a e it i t ok
  have edges := (Bool.and_eq_true_iff.mp graph).2
  have yes : active t.valuation.rf.pnvi (3 : Fin Branch.Rows) = true :=
    (rf.guards t.valuation.rf rfs (3 : Fin Branch.Rows)).symm.trans sel.yesActive
  have shared : SharedSpan t.valuation := by
    intro j mem
    apply ptr.footprint t.valuation.rf.pnvi pnvi j
    rw [observedActive s t.valuation.rf.pnvi j]
    simp only [footprintRows, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with eq | eq | eq | eq <;> subst j
    · rfl
    · rfl
    · exact congrArg (some ∘ GuardBinding.Semantics.Value.bool) yes
    · rfl
  have payload₁ := write.activeWrite target t.valuation.rf.write wr setup 0 rfl
  have payload₃ := write.activeWrite target t.valuation.rf.write wr setup 1 yes
  obtain ⟨ini, run⟩ := p.operates labels
  have value : p.value = 23 := by simp [Prepared.value, old, cmp, arm]
  have held : Mem.Concrete.InitializedInt.Holds p.slot.memory p.slot.id p.slot.addr p.old := p.slot.initialized
  exact ⟨roles, p.erased.sourceSites, edges, modelGraph, ini, old ▸ held, value ▸ run,
    sel, ret, shared, payload₁, payload₃⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Initialized
