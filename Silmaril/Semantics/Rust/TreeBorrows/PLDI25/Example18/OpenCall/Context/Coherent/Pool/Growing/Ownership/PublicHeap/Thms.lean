module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicHeap.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicHeap.Resource

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicHeap

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Iris Iris.BI

variable {GF : BundledGFunctors} [TagView.Resource GF] [CallResource.Public.Resource GF]
variable {tags publicCalls : GName} {view view' : HeapletView} {owners owners' : CallMap}
variable {t s t' s' : Sparse.State}
local bi (IProp GF)

/-- Both empty physical entry heaps satisfy the clause without resources. -/
theorem empty :
    ⊢ Related (GF := GF) tags publicCalls view owners Sparse.empty Sparse.empty :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicHeap.empty

/-- When every present target byte is actually private, no scalar fragments
are required. This is useful before publishing a fully represented writer. -/
theorem of_private (domain : ∀ loc, (s.heap loc).isSome = (t.heap loc).isSome)
    (privateAt : ∀ loc, (t.heap loc).isSome = true → view.privateAt owners loc) :
    ⊢ Related (GF := GF) tags publicCalls view owners t s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicHeap.of_private domain privateAt

/-- Erase only the heap resources. The existing directional proof supplies
the independent block, freshness, call and ownership clauses. -/
theorem project {scalar : Sparse.Scalar → Sparse.Scalar → Prop}
    (state : StateRel scalar view owners t s) :
    Related (GF := GF) tags publicCalls view owners t s ⊢
      ⌜StateRel PublicScalar.Observation view owners t s⌝ :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicHeap.project state

/-- A present byte outside the private interpretation has the public
assertion at its actual physical location. -/
theorem at_public {loc : Location} (present : (t.heap loc).isSome = true)
    (noPrivate : ¬ view.privateAt owners loc) :
    Related (GF := GF) tags publicCalls view owners t s ⊢
      PublicScalar.At tags publicCalls t s loc :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicHeap.at_public present noPrivate

/-- Preserve all locations outside an explicit effect footprint. The
footprint includes both modified bytes and locations that can lose their
private witness. The caller restores the actual resource at each covered byte. -/
theorem update (footprint : Location → Prop)
    (domain : ∀ loc, (s'.heap loc).isSome = (t'.heap loc).isSome)
    (targetFrame : ∀ loc, ¬ footprint loc → t'.heap loc = t.heap loc)
    (sourceFrame : ∀ loc, ¬ footprint loc → s'.heap loc = s.heap loc)
    (privateFrame : ∀ loc, ¬ footprint loc → view.privateAt owners loc → view'.privateAt owners' loc) :
    ⊢ Related (GF := GF) tags publicCalls view owners t s -∗
      (□ ∀ loc : Location, ⌜footprint loc ∧ (t'.heap loc).isSome = true⌝ -∗
        PublicScalar.At tags publicCalls t' s' loc ∨ ⌜view'.privateAt owners' loc⌝) -∗
      Related tags publicCalls view' owners' t' s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicHeap.update footprint domain targetFrame sourceFrame privateFrame

/-- Publish a byte without changing either physical heap. Other locations
retain their public assertion or their private witness. -/
theorem publish {loc : Location} (privateFrame : ∀ other, other ≠ loc →
    view.privateAt owners other → view'.privateAt owners' other) :
    ⊢ Related (GF := GF) tags publicCalls view owners t s -∗
      PublicScalar.At tags publicCalls t s loc -∗ Related tags publicCalls view' owners' t s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicHeap.publish privateFrame

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicHeap
