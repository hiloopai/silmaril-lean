module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (Program seq)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Example18.Entry.Interleaved.FinitePools.Fork

theorem split_byte {view : HeapletView} {assigned : Assignment} {parent fresh : Nat}
    {child : Block → Bool} {block : Block} {tag : Sparse.NumericTag}
    {value : Sparse.Scalar} {state : Sparse.State} (held : LocalByte view assigned parent block tag value state) :
    LocalByte view (split assigned parent fresh child) (if child block then fresh else parent) block tag value state := by
  refine ⟨?_, held.localAt, held.byte, held.root⟩
  cases chosen : child block <;> simp [split, held.owned, chosen]

theorem split_sibling {view : HeapletView} {assigned : Assignment} {parent fresh i : Nat}
    {child : Block → Bool} {block : Block} {tag : Sparse.NumericTag}
    {value : Sparse.Scalar} {state : Sparse.State} (other : i ≠ parent)
    (held : LocalByte view assigned i block tag value state) :
    LocalByte view (split assigned parent fresh child) i block tag value state :=
  ⟨by simp [split, held.owned, other], held.localAt, held.byte, held.root⟩

theorem split_at_fork {program : Program} {p p' : Example18.Pool} {i : Nat}
    {child parent : Source.Expr} {spawned : List Source.Expr}
    {assigned : Assignment} (inside : AssignedWithin assigned p) (transfer : Block → Bool)
    (atParent : p.threads[i]? = some (.inl (seq (.fork child) parent)))
    (actual : Step program p i spawned p') :
    spawned = [child] ∧ p'.state = p.state ∧ p'.threads[p.threads.length]? = some (asThread child) ∧
      AssignedWithin (split assigned i p.threads.length transfer) p' := by
  obtain ⟨rfl, rfl⟩ := fork_selected_inv atParent actual
  refine ⟨rfl, rfl, by simp [replaceAndAppend, Concurrent.Pool.replace], ?_⟩
  intro b slot held
  simp only [split] at held
  split at held
  · cases Option.some.inj held
    simp [replaceAndAppend, Concurrent.Pool.replace]
  · have old := inside b slot held
    simp [replaceAndAppend, Concurrent.Pool.replace]
    omega

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
