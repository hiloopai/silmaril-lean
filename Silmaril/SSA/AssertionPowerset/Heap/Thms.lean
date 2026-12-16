module

public import Silmaril.SSA.AssertionPowerset.Heap.Defs
import Silmaril.Proofs.SSA.AssertionPowerset.Heap.Maps

@[expose] public section

namespace Silmaril.SSA.AssertionPowerset.Heap

open Silmaril.Relational.UB
variable {L V X : Type} {a b : Heap L V}

instance sepAlg : SSA.SepAlg (Heap L V) where
  Join := Union
  emp := empty
  join_emp _ _ := Or.inr ⟨rfl, rfl⟩
  join_comm := by exact @Proofs.union_comm L V
  join_assoc := by exact @Proofs.union_assoc L V
  join_func := by exact @Proofs.union_func L V
  join_cancel h k := by exact Proofs.union_cancel h k

theorem ext (h : ∀ i, a.get i = b.get i) : a = b :=
  Proofs.ext h

theorem disjoint_iff : (∃ w, Union a b w) ↔ ∀ i, a.get i = none ∨ b.get i = none :=
  Proofs.disjoint_iff

theorem fresh [Infinite L] (a : Heap L V) : ∃ i, a.get i = none :=
  Proofs.fresh a

theorem read_known {i : L} {v : V} (h : a.get i = some v) (k : V → Beh (Heap L V) X) :
    seq (read i) k a = k v a :=
  Proofs.read_known h k

variable [DecidableEq L] {c : Heap L V}

theorem get_put (a : Heap L V) (i : L) (v : Option V) : (a.put i v).get i = v :=
  Proofs.get_put a i v

theorem put_put (a : Heap L V) (i : L) (v w : Option V) :
    (a.put i v).put i w = a.put i w :=
  Proofs.put_put a i v w

theorem put_get (a : Heap L V) (i : L) : a.put i (a.get i) = a :=
  Proofs.put_get a i

theorem union_put (h : Union a b c) {i : L} (hi : b.get i = none) (v : Option V) :
    Union (a.put i v) b (c.put i v) :=
  Proofs.union_put h hi v

theorem wp_alloc (v : V) (a : Heap L V) (Q : L × Heap L V → Prop) :
    Catastrophic.wp Q (alloc v a) ↔ ∀ i, a.get i = none → Q (i, a.put i (some v)) :=
  Proofs.wp_alloc v a Q

theorem write_same {i : L} {v : V} (h : a.get i = some v) (c : Beh (Heap L V) X) :
    seq (write i v) (fun _ => c) a = c a :=
  Proofs.write_same h c

theorem write_write (i : L) (v w : V) :
    seq (write i v) (fun _ => write i w) = write i w :=
  Proofs.write_write i v w

theorem write_free (i : L) (v : V) :
    seq (write i v) (fun _ => free i) = free i :=
  Proofs.write_free i v

theorem alloc_write (v w : V) (k : L → Beh (Heap L V) X) :
    seq (alloc v) (fun i => seq (write i w) (fun _ => k i)) = seq (alloc w) k :=
  Proofs.alloc_write v w k

theorem alloc_free [Infinite L] (v : V) :
    seq (alloc v) free = (ret () : Beh (Heap L V) Unit) :=
  Proofs.alloc_free v

end Silmaril.SSA.AssertionPowerset.Heap
