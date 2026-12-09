module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicScalar.Defs

@[expose] public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicHeap

open Example18
open Iris Iris.BI

variable {GF : BundledGFunctors} [TagView.Resource GF] [CallResource.Public.Resource GF]
local bi (IProp GF)

/-- The directional public-heap clause. The physical domains agree. A
present target byte has a resource-valued public observation or a private
witness from the actual heaplet and call projections. -/
def Related (tags publicCalls : GName) (view : HeapletView) (owners : CallMap)
    (t s : Sparse.State) : IProp GF :=
  iprop(⌜∀ loc, (s.heap loc).isSome = (t.heap loc).isSome⌝ ∗
    □ ∀ loc : Location, ⌜(t.heap loc).isSome = true⌝ -∗
      PublicScalar.At tags publicCalls t s loc ∨ ⌜view.privateAt owners loc⌝)

instance related_persistent (tags publicCalls : GName) (view : HeapletView) (owners : CallMap)
    (t s : Sparse.State) : Persistent (Related (GF := GF) tags publicCalls view owners t s) := by
  unfold Related
  infer_instance

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicHeap
