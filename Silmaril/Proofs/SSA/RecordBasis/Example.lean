module

public import Silmaril.SSA.RecordBasis.Example.Defs
import Silmaril.Proofs.SSA.RecordBasis.Minimal

public section

namespace SSA.RecordBasis.Proofs

open Ref SSA.Std Nom SepAlg Example

private theorem compatible_cells {a b : ℕ} (ne : a ≠ b) (m n : ℕ) :
    Compatible (Heap.single a (.num m)) (Heap.single b (.num n)) := by
  let p := Heap.single a (.num m)
  let q := Heap.single b (.num n)
  have j : Join p q (Heap.union p q) := ⟨by simp [p, q, ne], rfl⟩
  exact ⟨_, _, _, join_comm j, j⟩

private theorem fixed_size {δ : (model ℕ).env [Example.Loc]} {m n : ℕ} {w : Heap ℕ}
    (h : w ∈ ((Example.cell m).or (Example.cell n)).sat δ) : w.dom.card = 1 := by
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp

theorem cells_reduced {m n : ℕ} (ne : m ≠ n) : Reduced (Example.cell m) (Example.cell n) := by
  constructor
  · intro γ p f w hp hw j
    by_contra h
    have i := smaller j h
    rw [fixed_size hp, fixed_size hw] at i
    exact Nat.lt_irrefl _ i
  · intro δ
    apply Set.disjoint_left.mpr
    rintro _ ⟨_, rfl⟩ ⟨_, eq⟩
    exact ne (Val.num.inj (single_inj eq).2)
  · rintro ⟨γ, x⟩ _ h
    change supp (𝔸 := ℕ) (x : ℕ) ⊆ supp γ at h
    rw [supp_name, supp_punit] at h
    exact Finset.notMem_empty x (h (Finset.mem_singleton_self x))
  · intro δ w hw
    rcases hw with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · have c := compatible_cells (Nat.ne_of_lt (Nat.lt_succ_self a)) m n
      exact ⟨.inl ⟨a, rfl⟩, _, ⟨⟨a, rfl⟩, _, ⟨a+1, rfl⟩, c⟩, .refl⟩
    · have c := compatible_cells (Nat.ne_of_gt (Nat.lt_succ_self a)) m n
      exact ⟨.inr ⟨a, rfl⟩, _, ⟨⟨a+1, rfl⟩, _, ⟨a, rfl⟩, c⟩,
        .single ⟨.inl ⟨a+1, rfl⟩, .inr ⟨a, rfl⟩, c⟩⟩
  · rintro ⟨γ, x⟩ w hw
    have j := join_comm (join_emp w)
    exact ⟨hw, w, ⟨hw, Nat.succ x, Nat.ne_of_gt (Nat.lt_succ_self x), w, hw, w, _, _, j, j⟩, .refl⟩

end SSA.RecordBasis.Proofs
