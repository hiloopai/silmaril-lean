module

public import Silmaril.SSA.AssertionPowerset.Heap.Thms

/-!
# Single-cell equations on *all* input heaps

Neel Krishnaswami, *ssa-v2*, `notes/lab-assertions-ideas.md` §5.1.
See NOTICES/KrishnaswamiSSA. These new proofs complement `write_write`,
`write_free`, `alloc_write` and `alloc_free`. They equate catastrophic
behaviours even at heaps where the program faults. Syntactic derivations
with endpoint typings are in `AssertionPowerset.HeapDerived.Thms`.
-/

public section

namespace Silmaril.SSA.AssertionPowerset.Heap

open Silmaril.Relational.UB
variable {L V X : Type}

/-- RR. Both reads observe the same contents. -/
theorem read_read (i : L) (k : V → V → Beh (Heap L V) X) :
    seq (read i) (fun v => seq (read i) (k v)) = seq (read i) (fun v => k v v) := by
  funext a
  cases e : a.get i <;> simp [seq, read, e]

variable [DecidableEq L]

/-- RW. Restoring the observed value has no effect. -/
theorem read_write (i : L) (k : V → Beh (Heap L V) X) :
    seq (read i) (fun v => seq (write i v) (fun _ => k v)) = seq (read i) k := by
  funext a
  cases e : a.get i with
  | none => simp [seq, read, e]
  | some _ => rw [read_known e, read_known e, write_same e]

/-- WR. Forward the newly written value. -/
theorem write_read (i : L) (v : V) (k : V → Beh (Heap L V) X) :
    seq (write i v) (fun _ => seq (read i) k) = seq (write i v) (fun _ => k v) := by
  funext a
  cases e : a.get i <;> simp [seq, write, read, e, get_put]

/-- AR. The allocation address can still escape. -/
theorem alloc_read (v : V) (k : L → V → Beh (Heap L V) X) :
    seq (alloc v) (fun i => seq (read i) (k i)) = seq (alloc v) (fun i => k i v) := by
  funext a
  refine wp_ext fun Q => ?_
  simp only [seq, Catastrophic.wp_bind, wp_alloc, read, get_put, Catastrophic.wp_pure]

/-- RF. The read result is unused. -/
theorem read_free (i : L) : seq (read i) (fun _ => free i) = (free i : Beh (Heap L V) Unit) := by
  funext a
  cases e : a.get i <;> simp [seq, read, free, e]

end Silmaril.SSA.AssertionPowerset.Heap
