module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.GuardJoin.Memory.Defs
import Silmaril.Proofs.Compiler.Core.GlobalBranch.StoreChainMemoryAlignment

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.GuardJoin

open Core.Dynamics Producer Preexec WitnessSmt
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat}
  {z : Choices (ids (preexec a l tid)).length}

/-- Exact ordered address/data agreement in the locally admitted scalar
slice. This concerns raw and static projected lists, not guarded edges. -/
theorem memory_alignment (g : Checked a l tid) (u : Inputs) (n : Nat)
    (o : Scoped.Result p (n+6+q.body.spine.stores.length) q.source)
    (h : run g z u _ = some o) (cut : MemoryCut a u n o) :
    o.raw.deps.addr = (source a l tid).deps.addr ∧ o.raw.deps.data = (source a l tid).deps.data ∧
    o.projected.deps.addr = (preexec a l tid).addr ∧ o.projected.deps.data = (preexec a l tid).data :=
  memoryAlignmentProof g u n o h cut

/-- Reuse the actual run and check only its local memory cuts. -/
def memoryRun (g : Checked a l tid) (z : Choices (ids (preexec a l tid)).length)
    (u : Inputs) (n : Nat) : Option {o : Scoped.Result p (n+6+q.body.spine.stores.length) q.source //
      o.raw.deps.addr = (source a l tid).deps.addr ∧ o.raw.deps.data = (source a l tid).deps.data ∧
      o.projected.deps.addr = (preexec a l tid).addr ∧ o.projected.deps.data = (preexec a l tid).data} := do
  let ⟨o,h⟩ ← (run g z u _).attach
  let ⟨cut⟩ ← checkMemoryCut a u n o
  return ⟨o,memory_alignment g u n o h cut⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.GuardJoin
