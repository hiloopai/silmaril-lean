module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.GuardJoin.Control.Thms
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.GuardJoin.Memory.Thms

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.GuardJoin

open Core.Dynamics Producer Preexec WitnessSmt
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat}

def checkStructuralMemoryCut (a : Ranked.Projection q slot) (u : Inputs) (n : Nat)
    (o : Scoped.Result p (n+6+q.body.spine.stores.length) q.source) : Option (PLift (MemoryCut a u n o)) := do
  let c := q.body.spine
  let ⟨f,hf⟩ ← (ReaderFrame.split c.reader.source).attach
  let ⟨h,hm⟩ ← ReaderFrame.TaintCuts.checkStructural o.taintScope u.pureExpand n c.readerPath
    (Taint.globals [p.global.name]) f (guardId a) (resultId a)
  return ⟨⟨f,hf,h,hm⟩⟩

/-- Ordered list agreement at the raw and static projected boundaries,
not at the guard-restricted or solver/CAT boundary. -/
structure Dependencies (a : Ranked.Projection q slot) (l : LocationInput p) (tid n : Nat)
    (o : Scoped.Result p (n+6+q.body.spine.stores.length) q.source) : Prop where
  rawAddr : o.raw.deps.addr = (source a l tid).deps.addr
  rawData : o.raw.deps.data = (source a l tid).deps.data
  rawCtrl : o.raw.deps.ctrl = (source a l tid).deps.ctrl
  projectedAddr : o.projected.deps.addr = (preexec a l tid).addr
  projectedData : o.projected.deps.data = (preexec a l tid).data
  projectedCtrl : o.projected.deps.ctrl = (preexec a l tid).ctrl

/-- Retain the successful producer call and its structural evidence so that
clients need not reconstruct or compare its output. -/
structure StructuralOrigin (g : Checked a l tid) (z : Choices (ids (preexec a l tid)).length)
    (u : Inputs) (n : Nat) (o : Scoped.Result p (n+6+q.body.spine.stores.length) q.source) : Prop where
  dependencies : Dependencies a l tid n o
  unique : UniqueUIDs a u
  produced : run g z u _ = some o
  cut : Cut a o.scope n

/-- Run the actual scoped producer and use only structural reader admissions.
Keep the local evidence, with no comparison of final-output lists. -/
def structuralRunWithOrigin (g : Checked a l tid) (z : Choices (ids (preexec a l tid)).length) (u : Inputs)
    (n : Nat) : Option {o : Scoped.Result p (n+6+q.body.spine.stores.length) q.source // StructuralOrigin g z u n o} := do
  let ⟨unique⟩ ← checkUIDs a u
  let ⟨o,h⟩ ← (run g z u _).attach
  let ⟨cut⟩ ← checkCut a o.scope n true
  let ⟨memory⟩ ← checkStructuralMemoryCut a u n o
  have ctrl : CtrlCut a u n o := by
    obtain ⟨f,hf,c,_⟩ := memory
    exact ⟨f,hf,⟨c⟩⟩
  let ⟨rc,pc⟩ := ctrl_alignment g u unique n o h cut ctrl
  let ⟨ra,rd,pa,pd⟩ := memory_alignment g u n o h memory
  return ⟨o,⟨ra,rd,rc,pa,pd,pc⟩,unique,h,cut⟩

/-- Combined agreement, retaining the original interface for clients that do
not need the successful call and local admissions. -/
def structuralRun (g : Checked a l tid) (z : Choices (ids (preexec a l tid)).length) (u : Inputs)
    (n : Nat) : Option {o : Scoped.Result p (n+6+q.body.spine.stores.length) q.source // Dependencies a l tid n o} :=
  (structuralRunWithOrigin g z u n).map fun ⟨o,h⟩ => ⟨o,h.dependencies⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.GuardJoin
