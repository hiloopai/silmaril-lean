module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Receipt.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.Defs

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.Receipt

open Core Core.Dynamics Preexec PreexecCat
open Silmaril.Compiler.Core.Verified.GlobalReader
open Skeleton (Upstream Emission)

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat}
  {g : Checked a l tid} {u : Upstream} {es : List Emission}

/-- A typed equivalence which realizes the rooted occurrence map, not an
identification of numeric Event IDs and local vertex ordinals. -/
structure EventProjection (k : Static g u es) where
  equiv : Fin Branch.Rows ≃ Vertex (preexec a l tid)
  upstream : ∀ i, k.upstreamId (equiv i) = some i.val

@[expose] def Static.eventIds (k : Static g u es) : List Nat := k.bindings.map fun b => b.1.aid

theorem Static.eventIds_length (k : Static g u es) :
    k.eventIds.length = (ids (preexec a l tid)).length := by
  simpa [Static.eventIds] using congrArg List.length k.localDomain

/-- Find the binding for an Event and use its position in the checked local order. -/
@[expose] def Static.vertexOfEvent (k : Static g u es) (h : k.eventIds.Perm (List.range Branch.Rows))
    (i : Fin Branch.Rows) : Vertex (preexec a l tid) :=
  ⟨k.eventIds.idxOf i.val, k.eventIds_length ▸
    List.idxOf_lt_length_of_mem (h.mem_iff.mpr (List.mem_range.mpr i.isLt))⟩

/-- Read the installed ID from the binding at this local vertex. -/
@[expose] def Static.eventOfVertex (k : Static g u es) (h : k.eventIds.Perm (List.range Branch.Rows))
    (v : Vertex (preexec a l tid)) : Fin Branch.Rows :=
  ⟨k.eventIds[v.val]'(k.eventIds_length.symm ▸ v.isLt),
    List.mem_range.mp (h.mem_iff.mp (List.getElem_mem _))⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.Receipt
