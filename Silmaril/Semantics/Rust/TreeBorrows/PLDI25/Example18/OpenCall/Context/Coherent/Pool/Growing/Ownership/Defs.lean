module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership

open OpenCall (overwrite)

/-- A block can belong to a single physical slot. This assignment records
model-local ownership of whole blocks. -/
abbrev Assignment := Block → Option Nat

/-- The one-byte local-root instance. The fragment includes the current source
value and tree, and the target-side local heaplet classifier. -/
structure LocalByte (view : HeapletView) (assigned : Assignment) (i : Nat)
    (block : Block) (tag : Sparse.NumericTag) (value : Sparse.Scalar) (source : Sparse.State) : Prop where
  owned : assigned block = some i
  localAt : view.localAt (block, 0)
  byte : source.heap (block, 0) = some value
  root : source.blocks block = some [Entry.Allocation.root tag]

/-- The exact permit remains stable for every foreign block. -/
@[expose] def SiblingFrame (assigned : Assignment) (i : Nat) (s s' : Sparse.State) : Prop :=
  ∀ j b, j ≠ i → assigned b = some j →
    s'.blocks b = s.blocks b ∧ ∀ off, s'.heap (b, off) = s.heap (b, off)

/-- The only memory-changing effect is a source overwrite of an owned
local byte. The operational rule is checked from the fragment. -/
inductive Effect (view : HeapletView) (assigned : Assignment) (i : Nat) (t s : Sparse.State) :
    Sparse.State → Sparse.State → Prop where
  | pure : Effect view assigned i t s t s
  | write {block : Block} {tag : Sparse.NumericTag} {old value : Sparse.Scalar} :
      LocalByte view assigned i block tag old s →
      Effect view assigned i t s t (overwrite s (block, 0) value)

/-- The restored pure world and the updated selected and framed sibling
fragments after one private store. -/
structure Restored (rel : OpenCall.ScalarRel) (view : HeapletView) (owners : CallMap)
    (assigned : Assignment) (i : Nat) (block : Block) (tag : Sparse.NumericTag) (value : Sparse.Scalar)
    (t s s' : Sparse.State) : Prop where
  related : StateRel rel view owners t s'
  wf : Source.StateWF s'
  selected : LocalByte view assigned i block tag value s'
  siblings : SiblingFrame assigned i s s'
  effect : Effect view assigned i t s t s'

/-- Meaning of the indexed block assignment in the current physical pool. -/
@[expose] def AssignedWithin (assigned : Assignment) (p : Example18.Pool) : Prop :=
  ∀ b i, assigned b = some i → i < p.threads.length

/-- Transfer the indicated parent blocks to the fresh child. -/
@[expose] def split (assigned : Assignment) (parent fresh : Nat) (child : Block → Bool) : Assignment :=
  fun b => if assigned b = some parent ∧ child b = true then some fresh else assigned b

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
