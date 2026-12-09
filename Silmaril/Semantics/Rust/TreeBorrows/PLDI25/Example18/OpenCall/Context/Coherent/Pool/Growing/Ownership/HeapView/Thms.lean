module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.HeapView.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.HeapView.Resources

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.HeapView

open OpenCall (Program ScalarRel overwrite)
open Entry.Interleaved.FinitePools
open Ownership.Dynamic (Plan WithPlans)
open Iris Iris.Algebra Iris.Std Iris.Std.PartialMap

attribute [local instance] lexOrd

variable {GF : BundledGFunctors} [Resource GF]

local bi (IProp GF)

variable {γ : GName} {m : Map} {view : HeapletView} {assigned : Assignment}
variable {s : Sparse.State} {i : Nat} {block : Block} {tag : Sparse.NumericTag}
variable {old value : Sparse.Scalar}

/-- Overwrite a private byte with full authority and its full fragment, framing any Iris resource. -/
theorem write (frame : IProp GF) :
    let back := overwrite s (block, 0) value;
    ⊢ Interpreted γ m s ∗ OwnByte γ view assigned i block tag old s ∗ frame ==∗
      Interpreted γ (writeByte m block tag value) back ∗
      OwnByte γ view assigned i block tag value back ∗ frame :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.HeapView.write frame

/-- Validate a fragment of any fraction against the authority and the physical source heap. -/
theorem fragment_valid {key : Key} {bytes : Contents} {dq : DFrac} :
    ⊢ ghost_map_elem γ dq key bytes ∗ Interpreted γ m s -∗
      ⌜get? m key = some bytes ∧ ∀ off v, get? bytes off = some v →
        s.heap (key.2, off) = some v⌝ ∗ ghost_map_elem γ dq key bytes ∗ Interpreted γ m s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.HeapView.fragment_valid

/-- The authority update retains every distinct key. -/
theorem untouched_lookup {key : Key} {bytes : Contents}
    (apart : (tag, block) ≠ key) (before : get? m key = some bytes) :
    get? (writeByte m block tag value) key = some bytes :=
  (get?_insert_ne apart).trans before

/-- A full selected fragment excludes any other fragment at the same key and ghost name. -/
theorem excludes_duplicate {j : Nat} {bytes : Contents} {dq : DFrac} :
    ⊢ OwnByte γ view assigned j block tag old s -∗ ghost_map_elem γ dq (tag, block) bytes -∗ ⌜False⌝ :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.HeapView.excludes_duplicate

/-- Move or retain a local fragment under the assignment split, using the same ghost resource once. -/
theorem reassign {parent fresh j : Nat} {transfer : Block → Bool} :
    ⊢ OwnByte γ view assigned j block tag old s -∗
      OwnByte γ view (split assigned parent fresh transfer)
        (if j = parent ∧ transfer block = true then fresh else j) block tag old s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.HeapView.reassign

/-- Transport the physical interpretation of an untouched sibling fragment. -/
theorem frame_sibling {j : Nat} {s' : Sparse.State}
    (apart : j ≠ i) (unchanged : SiblingFrame assigned i s s') :
    ⊢ OwnByte γ view assigned j block tag old s -∗ OwnByte γ view assigned j block tag old s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.HeapView.frame_sibling apart unchanged

section Physical

variable {rel : ScalarRel} {owners : CallMap} {plans : List Plan}
variable {t src t' : Example18.Pool} {target source : Program}

/-- Restore the source authority after matching the actual target selection with a source store and discard. -/
theorem store_step {tail : Plan} {spawned : List Source.Expr}
    (held : WithPlans rel view owners assigned plans t src)
    (found : plans[i]? = some (.store block tag value tail))
    (actual : Fork.Step target t i spawned t') (frame : IProp GF) :
    let back := src.replace i (tail.thread false) (overwrite src.state (block, 0) value);
    ⊢ Interpreted γ m src.state ∗ OwnByte γ view assigned i block tag old src.state ∗ frame ==∗
      ⌜spawned = [] ∧ Concurrent.PoolSteps (Entry.Scheduled.Step source) src [i, i] back ∧
        WithPlans rel view owners assigned (plans.set i tail) t' back ∧
        SiblingFrame assigned i src.state back.state⌝ ∗
      Interpreted γ (writeByte m block tag value) back.state ∗
      OwnByte γ view assigned i block tag value back.state ∗ frame :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.HeapView.store_step held found actual frame

/-- Match the physical fork and route an old private fragment under the split at the actual append index. -/
theorem fork_step {j : Nat} {parent child : Plan} {spawned : List Source.Expr}
    (held : WithPlans rel view owners assigned plans t src)
    (found : plans[i]? = some (.fork parent child))
    (actual : Fork.Step target t i spawned t') (frame : IProp GF) :
    let fresh := t.threads.length
    let tail := Plan.discard (.val [.poison]) parent
    let back := Fork.replaceAndAppend src i (tail.thread false) src.state [child.code false]
    let next := split assigned i fresh child.transfer;
    ⊢ Interpreted γ m src.state ∗ OwnByte γ view assigned j block tag old src.state ∗ frame -∗
      ⌜spawned = [child.code true] ∧ Fork.Step source src i [child.code false] back ∧
        WithPlans rel view owners next (plans.set i tail ++ [child]) t' back ∧
        back.threads[fresh]? = some (child.thread false)⌝ ∗
      Interpreted γ m back.state ∗
      OwnByte γ view next (if j = i ∧ child.transfer block = true then fresh else j)
        block tag old back.state ∗ frame :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.HeapView.fork_step held found actual frame

end Physical

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.HeapView
