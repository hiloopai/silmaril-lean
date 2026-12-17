module

public import Silmaril.SSA.LoopObservation.Example.Defs
import Silmaril.Proofs.SSA.LoopObservation.Domain

/-! # A one-cell obstruction to case (b) of Krishnaswami's loop simulation -/

public section

namespace SSA.LoopRetraction.Observation.Example.Proofs

open Designated Designated.Ref Designated.SC.Std SepAlg
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

omit [Infinite A] in
private theorem single {a b : A} {n m : ℕ} {f v g : Heap A}
    (j : Join (Heap.single a (.num n)) f v)
    (k : Join v g (Heap.single b (.num m))) : n = m ∧ f = emp := by
  have grows {p q r : Heap A} (hj : Join p q r) : p.dom ⊆ r.dom := by
    rw [Heap.join_dom hj]; exact Finset.subset_union_left
  have ha : a ∈ (Heap.single a (.num n)).dom := Finset.mem_singleton_self a
  have e : a = b := Finset.mem_singleton.mp (grows k (grows j ha))
  subst b
  have hn : (Heap.single a (.num n)).val a = some (.num n) := by simp [Heap.single, Heap.set]
  have hm := Heap.join_val k (Heap.join_val j hn)
  refine ⟨?_, Heap.ext_val (funext fun x => Heap.val_eq_none ?_)⟩
  · simpa [Heap.single, Heap.set] using hm.symm
  · intro hx
    have e : x = a := Finset.mem_singleton.mp (grows k (grows (join_comm j) hx))
    exact Heap.not_mem_right j ha (e ▸ hx)

theorem fails : ¬ LabBound ((h A).ssubst (loop A)) (M A) := by
  intro ok
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  let w : LPart A (Heap A) (thr A).Fml := ((Heap.single a (.num 0), emp), emp)
  have hw : w ∈ (M A).at PUnit.unit PUnit.unit := ⟨⟨a, 0, rfl, rfl⟩, rfl, rfl⟩
  have hb := ok _ _ w hw
  obtain ⟨x, _, f, v, g, ⟨b, n, _, rfl⟩, j, k, go⟩ := hb
  obtain ⟨_, rfl⟩ := single j k
  obtain ⟨_, _, _, _, _, ⟨c, m, hm, rfl⟩, j', k', _⟩ :=
    go (Heap.single a (.num 1)) ⟨a, 1, Set.mem_univ _, rfl⟩ _ (join_emp _)
  exact Nat.zero_ne_one ((Set.mem_singleton_iff.mp hm).symm.trans (single j' k').1)

end SSA.LoopRetraction.Observation.Example.Proofs
