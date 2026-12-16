module

public import Silmaril.SSA.WitnessPackets.Example.Defs

/-! The tagged cell entry hides to a union with no reversible dispatcher. -/

public section

namespace SSA.WitnessPackets.Example.Proofs

open Ref Nom SSA.Std RecordSaturation SepAlg RecordBasis.Example

local notation "C" => RecordBasis.Example.cell

theorem hidden_tagged : hidden tagged = (C 0).or (C 1) := by
  apply Assn.ext
  rintro ⟨⟨⟩, x⟩
  ext w
  constructor
  · rintro ⟨y | y, _, h⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨.inl (Nat.succ x), Nat.succ_ne_self x, h⟩
    · exact ⟨.inr (Nat.succ x), Nat.succ_ne_self x, h⟩

private theorem tag_support (k : ℕ) :
    supp (𝔸 := ℕ) (Sum.inl k : ℕ ⊕ ℕ) = {k} ∧ supp (𝔸 := ℕ) (Sum.inr k : ℕ ⊕ ℕ) = {k} :=
  ⟨(Res.supp_inl k).trans (supp_name k), (Res.supp_inr k).trans (supp_name k)⟩

theorem invisible : visible tagged = .bot := by
  apply Assn.ext
  rintro ⟨⟨⟨⟩, y⟩, x⟩
  apply Set.eq_empty_of_forall_notMem
  rintro w ⟨h, v⟩
  change supp (𝔸 := ℕ) x ⊆ supp ((), y) at v
  rw [supp_name, supp_prod, supp_punit, Finset.empty_union] at v
  rcases y with k | k
  · rw [(tag_support k).1] at v
    exact h.1 (Finset.mem_singleton.mp (v (Finset.mem_singleton_self x))).symm
  · rw [(tag_support k).2] at v
    exact h.1 (Finset.mem_singleton.mp (v (Finset.mem_singleton_self x))).symm

theorem spare : SpareNames tagged := by
  rintro ⟨⟩ x w hw K size fresh
  rw [hidden_tagged] at hw
  have e : K.card = 1 := by
    rw [size, missing, supp_punit, supp_name, Finset.sdiff_empty, Finset.card_singleton]
  obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp e
  have ne : k ≠ x := by
    intro eq
    have hx := Finset.disjoint_left.mp fresh (Finset.mem_singleton_self k)
    apply hx
    rw [supp_prod, supp_name]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton.mpr eq))
  rcases hw with h | h
  · exact ⟨.inl k, (tag_support k).1.ge, w, emp, ⟨ne, h⟩, trivial, join_emp w⟩
  · exact ⟨.inr k, (tag_support k).2.ge, w, emp, ⟨ne, h⟩, trivial, join_emp w⟩

theorem not_recoverable : ¬ BaseRecordEquality.Recoverable (.arr Loc (hidden tagged) .none) := by
  rw [hidden_tagged]
  intro h
  let w := Heap.single 2 (.num 0) (𝔸 := ℕ)
  have j := join_comm (join_emp w)
  have e : (0 : ℕ) = 1 := h () j j (.inl ⟨2, rfl⟩) (.inl ⟨2, rfl⟩)
  exact Nat.zero_ne_one e

end SSA.WitnessPackets.Example.Proofs
