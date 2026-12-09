module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.GuardJoin.Alignment.Defs
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Taint.Reader.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.GuardJoin

open Core.Dynamics Producer
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}

/-- The finite taint cuts at the expanded reader, not a test of the final
raw or projected dependency lists. -/
def CtrlCut (a : Ranked.Projection q slot) (u : Inputs) (n : Nat)
    (o : Scoped.Result p (n+6+q.body.spine.stores.length) q.source) : Prop :=
  let c := q.body.spine
  ∃ f, ReaderFrame.split c.reader.source = some f ∧
    Nonempty (ReaderFrame.TaintCuts o.taintScope u.pureExpand n c.readerPath (Taint.globals [p.global.name]) f (guardId a))

def checkCtrlCut (a : Ranked.Projection q slot) (u : Inputs) (n : Nat)
    (o : Scoped.Result p (n+6+q.body.spine.stores.length) q.source) : Option (PLift (CtrlCut a u n o)) := do
  let c := q.body.spine
  let ⟨f,hf⟩ ← (ReaderFrame.split c.reader.source).attach
  let h ← ReaderFrame.TaintCuts.check o.taintScope u.pureExpand n c.readerPath
    (Taint.globals [p.global.name]) f (guardId a) (some (resultId a))
  return ⟨⟨f,hf,⟨h⟩⟩⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.GuardJoin
