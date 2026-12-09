module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Defs

@[expose] public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation

open Iris Iris.Algebra Iris.Std.PartialMap
open TagView.Mixed (Views byteAt)

attribute [local instance] lexOrd

/-- Project the strong call interpretation's tag/location entries to the
path-indexed payload in StateRel. -/
def callProjection (layout : Sparse.Layout) (table : CallResource.Table) : CallMap :=
  fun c => (get? table c).map fun payload =>
    payload.toList.flatMap fun (tag, locations) =>
      locations.toList.map fun (loc, _) => (layout.path loc.1 tag, loc)

/-- The private witnesses in StateRel come from the actual target view
and tag-kind tables. The unique case uses a path from the shared layout. -/
def heapletProjection (layout : Sparse.Layout) (tags : TagView.Table)
    (target : HeapView.Map) : HeapletView where
  localAt loc :=
    ∃ tag, get? tags tag = some .localTag ∧ (TagView.viewByte target tag loc).isSome = true
  uniqueActiveAt path loc :=
    ∃ tag, layout.path loc.1 tag = path ∧ get? tags tag = some .active ∧
      (TagView.viewByte target tag loc).isSome = true

structure Names where
  calls : GName
  tags : GName
  target : GName
  source : GName

variable {GF : BundledGFunctors} [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]

local bi (IProp GF)

/-- One world for the supported write rule, with the pure state relation
indexed by the same tables as the owned authority. -/
def World (names : Names) (scalar : OpenCall.ScalarRel) (table : CallResource.Table)
    (tags : TagView.Table) (mt ms : HeapView.Map) (t s : Sparse.State)
    (reservedAt : Sparse.State → Location → Sparse.NumericTag → Sparse.Scalar → Prop := TagView.Mixed.ReservedControl) : IProp GF :=
  iprop(⌜StateRel scalar (heapletProjection s.blocks.layout tags mt)
      (callProjection s.blocks.layout table) t s⌝ ∗
    CallResource.World names.calls table t s ∗ Views names.tags names.target names.source tags mt ms t s reservedAt)

omit [CallResource.Resource GF] in
/-- Linear fragments used or returned by the selected physical store. -/
def Writer (names : Names) (kind : TagView.Kind) (loc : Location) (tag : Sparse.NumericTag)
    (target source : Sparse.Scalar) : IProp GF :=
  iprop(TagView.Fragment names.tags tag kind ∗
    ghost_map_elem names.target (.own 1) (tag, loc.1) (byteAt loc.2 target) ∗
    ghost_map_elem names.source (.own 1) (tag, loc.1) (byteAt loc.2 source))

/-- A selected continuation stays at the physical index and all other
thread slots keep their lookup, including out-of-bounds lookups. -/
structure Resumed (i : Nat) (code : Source.Expr) (before after : Example18.Pool) : Prop where
  selected : after.threads[i]? = some (.inl code)
  foreign {j : Nat} : i ≠ j → after.threads[j]? = before.threads[j]?
  length : after.threads.length = before.threads.length

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation
