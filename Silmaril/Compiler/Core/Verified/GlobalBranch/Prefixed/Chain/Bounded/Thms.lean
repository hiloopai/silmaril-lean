module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Bounded.Defs
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Bounded.Depth.Thms
import Silmaril.Proofs.Compiler.Core.GlobalBranch.BoundedReader

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Bounded

open Core Core.Dynamics CoreAdapter Continuation BodyRead.Wrapper
open Producer Generic.GuardJoin.Occurrence
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {fuel n : Nat}

/-- The actual reader inliner succeeds exactly below the run bound.
The structural walk budget already includes all prefix binders. -/
theorem register_iff (q : Selected p fuel) (a : EndOf q n) (d : Nat) (s : Stack) :
    register q a d s = some (entries q a) ↔ s.count (key (.sym a.ctl.runLabel)) < d :=
  Proofs.register_iff q a d s

/-- The same checked source supplies full-owner typed lookup, the erased
save and the nearest-frame jump, regardless of the ambient fallback. -/
theorem registered (q : Selected p fuel) (a : EndOf q n) : Registered q a :=
  Proofs.registered q a

/-- Execute the store binders from the separately initialized slot.
The reader retains its enclosing procedure return frame. -/
theorem reached (q : Selected p fuel) (a : EndOf q n)
    {file : Program} {seed : Mem.Concrete.State} {base : Env}
    (slot : Initializer.SlotRun p.global file seed base) (labels : Labels) :
    Registered q a ∧ ∃ mid, MemoryTrace.Run file labels (q.entry base slot.id slot.addr slot.memory)
      (List.replicate q.body.spine.stores.length "Store")
      ⟨.effectExpr q.body.spine.readerRaw (slotEnv p base slot.id slot.addr),q.stack,mid⟩ ∧
      Mem.Concrete.InitializedInt.Holds mid slot.id slot.addr (q.body.spine.last p.global.shape.literal) :=
  Proofs.reached q a slot labels

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Bounded
