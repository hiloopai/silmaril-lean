module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Comparison.Defs
import Silmaril.Proofs.Compiler.Core.GlobalBranch.Comparison.Correctness

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Initialized

open Core Core.Dynamics Skeleton

variable {c : Capture} {file : Program} {seed : Mem.Concrete.State} {base : Env}
  {p : Prepared c file seed base} {u : Upstream} {es : List Emission}
  {d : Dependencies.Capture} {m : MemoryAssertions.Capture}

/-- The certified initializer supplies the very slot consumed by the chosen
Raw reader schedule. The same typed occurrences link that schedule to the
admitted graph and result; PNVI indices are not Raw addresses. -/
theorem Prepared.compare (labels : Labels) (k : p.Skeleton u es) (pin : p.pin = true)
    (roles : p.roles k.bindings = true) (a : Admission.Slice) (e : Enumerator.Capture)
    (it : Enumerator.Iteration) (i : Admission.Inputs) (t : Admission.Table)
    (ok : Admission.check a e it i = some t) (graph : p.graphCheck k i.cat d i.graph = true)
    {s : Dependencies.StaticActivity k d i.guard} {l : ExactRf.Linked s m i.rf}
    (cat : CatSource.Linked l i.cat) (rf : ExactRf.Semantics.Attributed l)
    (ptr : PointerSupport.Semantics.Attributed s m i.location i.pointer)
    (write : WritePayload.Semantics.Attributed k.shape m i.pointer i.write)
    (target : TargetBounds.Linked s m i.bounds) (core : ReturnJoin.Core i.ret) :
    Comparison p labels k.bindings i.graph t i.ret :=
  compareProof labels k pin roles a e it i t ok graph cat rf ptr write target core

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Initialized
