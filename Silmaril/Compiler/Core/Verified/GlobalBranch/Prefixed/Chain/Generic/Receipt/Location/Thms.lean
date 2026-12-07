module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Receipt.Location.Defs

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.Receipt

open Skeleton Core Core.Dynamics PreexecCat
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat}
  {g : Checked a l tid} {u : Upstream} {es : List Emission}

/-- Success joins the provenance-derived IDs, the exact ordered equation, and
one same-model application bit to the same local cell. -/
theorem Sample.readWriteCell_sound {k : Static g u es} {pm : Projected.Capture} {r : Enumerator.Capture}
    {cat : CatSource.Capture} {deps : Dependencies.Capture} {n : Nat}
    (s : Sample k pm r cat deps n) {m : MemoryAssertions.Capture} {c : SameLocation.Capture}
    (link : SameLocation.Linked m c) (read write : Vertex (preexec a l tid))
    {entry : SameLocation.Entry} (h : s.readWriteCell link read write = some entry) :
    ∃ ri wi, k.upstreamId read = some ri ∧ k.upstreamId write = some wi ∧
      Nonempty (ReadWriteCellAgreement s.execution m c ri wi (g.loc read write) entry) := by
  unfold Sample.readWriteCell at h
  obtain ⟨cell, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact cell.property

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.Receipt
