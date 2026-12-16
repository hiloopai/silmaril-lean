module

public import Silmaril.SSA.Krishnaswami.Par.GhostAlongPeak.Thms
public import Silmaril.SSA.Krishnaswami.Model.HeapMachine.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Par.GhostAlongHeap

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/GhostAlongHeap.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Two heap rules, along frames, at the machine on heaps (notes/concurrent/theorems.md (A5))

The heap rules of `equations.md` 4.7 can be stated at `heapMachine 𝔸` (`Model/HeapMachine.lean`)
as `AgreeNom` between small trees, as the laws of the ghost operations are.  Two of them, as
instances of what is proved for any machine:

* `heap_agreeNom_read`: `read`, from a part that has the cell.  The step is the same beside
  every frame (`agreeAlong_op_ret`).
* `heap_agreeNom_alloc_free`: `alloc-free`.  The two steps come back to the part they began
  with (`Returns`), and beside every frame they have a run (`FrameRun`).
-/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- `read` (`equations.md` 4.7), along frames: a read of a cell whose contents are known is the
contents. -/
theorem heap_agreeNom_read {l : 𝔸} {v : Val 𝔸} {h : Heap 𝔸} (hv : h.val l = some v)
    (n : Finset 𝔸) :
    (heapMachine 𝔸).AgreeNom n (Tree.op (R := (heapSig 𝔸).R) ⟨HKind.read, l⟩) (Tree.ret v) h :=
  (agreeAlong_op_ret (M := heapMachine 𝔸) (a := ⟨HKind.read, l⟩) (b := v) fun g w hj => by
    rw [step_read, Heap.join_val hj hv]
    rfl).agreeNom n

variable {X : Type} [Nominal 𝔸 X]

omit [Nominal 𝔸 X] in
/-- An `alloc` and then a `free` of the cell returns. -/
theorem heap_returns_alloc_free (v : Val 𝔸) (h : Heap 𝔸) (u : X) :
    (heapMachine 𝔸).Returns h u 2
      (Tree.bind (Tree.op (R := (heapSig 𝔸).R) ⟨HKind.alloc, v⟩) fun x : 𝔸 =>
        Tree.bind (Tree.op (R := (heapSig 𝔸).R) ⟨HKind.free, x⟩) fun _ => Tree.ret u) h :=
  proof_heap_returns_alloc_free v h u

/-- `alloc-free` (`equations.md` 4.7), along frames: a cell that is allocated and freed at once
was never there. -/
theorem heap_agreeNom_alloc_free {v : Val 𝔸} {n : Finset 𝔸} {h : Heap 𝔸} (hh : supp h ⊆ n)
    {u : X} (hu : supp u ⊆ n) :
    (heapMachine 𝔸).AgreeNom n
      (Tree.bind (Tree.op (R := (heapSig 𝔸).R) ⟨HKind.alloc, v⟩) fun x : 𝔸 =>
        Tree.bind (Tree.op (R := (heapSig 𝔸).R) ⟨HKind.free, x⟩) fun _ => Tree.ret u)
      (Tree.ret u) h :=
  proof_heap_agreeNom_alloc_free hh hu

end Machine

end SSA
