module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.GuardJoin.Control.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.GuardJoin

open Core.Dynamics Producer
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}

/-- The reader's local taint transitions do not contribute memory
candidates. The prefix is not checked here, nor are the full raw or
projected dependency lists. -/
def MemoryCut (a : Ranked.Projection q slot) (u : Inputs) (n : Nat)
    (o : Scoped.Result p (n+6+q.body.spine.stores.length) q.source) : Prop :=
  let c := q.body.spine
  ∃ f, ReaderFrame.split c.reader.source = some f ∧
    ∃ h : ReaderFrame.TaintCuts o.taintScope u.pureExpand n c.readerPath (Taint.globals [p.global.name]) f (guardId a),
      h.MemoryClean

def checkMemoryCut (a : Ranked.Projection q slot) (u : Inputs) (n : Nat)
    (o : Scoped.Result p (n+6+q.body.spine.stores.length) q.source) : Option (PLift (MemoryCut a u n o)) := do
  let c := q.body.spine
  let ⟨f,hf⟩ ← (ReaderFrame.split c.reader.source).attach
  let h ← ReaderFrame.TaintCuts.check o.taintScope u.pureExpand n c.readerPath
    (Taint.globals [p.global.name]) f (guardId a) (some (resultId a))
  if hm : h.MemoryClean then return ⟨⟨f,hf,h,hm⟩⟩ else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.GuardJoin
