module

public import Silmaril.SSA.HeapLocal.Allocation.Thms

public section

namespace Silmaril.SSA.HeapLocal.Proofs

open _root_.SSA _root_.SSA.Nom HeapSlice
variable (A : Type) [DecidableEq A]

/-- Owning a cell and owning nothing cannot occur in the same fibre. -/
theorem product_empty : IsEmpty (product (pts A) (HeapSlice.unit A (Heap A))).carrier := by
  constructor
  intro p
  have he := congrArg Heap.dom (p.join.1.trans p.join.2.symm)
  change (Heap.single p.fst.1 p.fst.2).dom = ∅ at he
  simp at he

variable [Infinite A]

/-- Freeing a cell inhabits the domain of a putative Cartesian strength.
There is no total computation in its codomain. -/
theorem no_cartesian_strength :
    IsEmpty (Hom (product (pts A) (T false (HeapSlice.unit A (Heap A))))
      (T false (product (pts A) (HeapSlice.unit A (Heap A))))) := by
  constructor
  intro f
  let x : pts A := (Classical.choice (inferInstance : Nonempty A), Val.num 0)
  let p : product (pts A) (T false (HeapSlice.unit A (Heap A))) :=
    ⟨x, free A false x, (pts A).fp x, rfl, rfl⟩
  rcases Out.fresh (f p).run ∅ with h | ⟨_, y, _⟩
  · cases failure_iff.mp (h ▸ (f p).valid)
  · exact (product_empty A).false y

/-- Even partiality cannot make a Cartesian strength preserve the second projection. -/
theorem no_cartesian_projection (b : Bool)
    (f : Hom (product (pts A) (T b (HeapSlice.unit A (Heap A))))
      (T b (product (pts A) (HeapSlice.unit A (Heap A))))) :
    f.comp (map b (HeapSlice.snd _ _)) ≠ HeapSlice.snd _ _ := by
  let x : pts A := (Classical.choice (inferInstance : Nonempty A), Val.num 0)
  let p : product (pts A) (T b (HeapSlice.unit A (Heap A))) :=
    ⟨x, free A b x, (pts A).fp x, rfl, rfl⟩
  intro e
  rcases Out.fresh (f p).run ∅ with h | ⟨_, y, _⟩
  · have eq := congrArg (fun g : Hom _ (T b (HeapSlice.unit A (Heap A))) => (g p).run) e
    have he := map_fail (HeapSlice.snd (pts A) (HeapSlice.unit A (Heap A))) h
    cases he.symm.trans eq
  · exact (product_empty A).false y

end Silmaril.SSA.HeapLocal.Proofs
