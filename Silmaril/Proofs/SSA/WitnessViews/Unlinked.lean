module

public import Silmaril.Proofs.SSA.WitnessViews.Cycle

/-! # An unrelated private cell

Independent extension of **Neel Krishnaswami**’s *ssa-v2* base label equations.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/witness-views.md`.
-/

public section

namespace SSA.WitnessViews.Unlinked.Proofs

open Ref Nom SSA.Std SepAlg RecordBasis RecordSaturation
open Cycle (I Loc)
open SSA.WitnessViews.Proofs

theorem admitted {x y : ℕ} (h : x ≠ y) : Heap.single y (.num 0) ∈ loose.sat (((), y), x) :=
  ⟨h, rfl⟩

theorem one : OneOrbit loose := by
  intro γ x w y z h g
  have e : y = z := (single_inj (h.2.symm.trans g.2)).1
  exact ⟨1, one_smul _ _, one_smul _ _, one_smul _ _, (one_smul _ _).trans e⟩

theorem minimal : Antichain (hidden loose) := by
  rintro ⟨γ, x⟩ p f w ⟨y, _, h⟩ ⟨z, _, g⟩ j
  change p = Heap.single (y : ℕ) (.num 0) at h
  change w = Heap.single (z : ℕ) (.num 0) at g
  have s : (y : ℕ) ∈ w.dom := by
    rw [Heap.join_dom j, h, Heap.single_dom]
    exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
  rw [g, Heap.single_dom] at s
  have e := Finset.mem_singleton.mp s
  subst z
  have same := h.trans g.symm
  rw [same] at j
  exact join_cancel (join_comm j) (join_comm (join_emp w))

theorem invisible : (visible loose).Entails .bot := by
  rintro ⟨⟨γ, y⟩, x⟩ w ⟨h, s⟩
  change supp (𝔸 := ℕ) (x : ℕ) ⊆ supp (γ, (y : ℕ)) at s
  rw [supp_prod, supp_name, supp_name, supp_punit, Finset.empty_union] at s
  exact h.1 (Finset.mem_singleton.mp (s (Finset.mem_singleton_self _)))

theorem even_fixed : loose.Entails (ambiguous loose) := by
  rintro ⟨⟨γ, y⟩, x⟩ w h
  let a : ℕ := (x : ℕ)
  let b : ℕ := (y : ℕ)
  let z := a + b + 1
  have hx : z ≠ a := Nat.ne_of_gt (Nat.lt_succ_of_le (Nat.le_add_right _ _))
  have hy : z ≠ b := Nat.ne_of_gt (Nat.lt_succ_of_le (Nat.le_add_left _ _))
  exact ⟨h, z, hx, w, ⟨hy, h.2⟩, w, emp, emp, join_comm (join_emp w), join_comm (join_emp w)⟩

theorem same_heap : (hidden loose).Entails (ambiguous (hidden loose)) := by
  rintro ⟨γ, x⟩ w ⟨y, p⟩
  obtain ⟨_, z, ne, q, g, c⟩ := even_fixed ((γ, y), x) p
  exact ⟨⟨y, p⟩, z, ne, q, ⟨y, g⟩, c⟩

theorem unchanged : remainder loose = hidden loose := by
  apply Assn.ext
  intro δ
  ext w
  exact ⟨fun h => h.1, fun ⟨y, p⟩ => ⟨⟨y, p⟩, w, .inl ⟨y, even_fixed _ p⟩, .refl⟩⟩

theorem retained : retain loose = loose := by
  apply Assn.ext
  rintro ⟨⟨γ, y⟩, x⟩
  ext w
  exact ⟨fun h => h.1, fun p => ⟨p, ⟨x, y, p⟩, w, ⟨x, .inl ⟨y, even_fixed _ p⟩⟩, .refl⟩⟩

theorem no_stage : ¬ EntryExchange.Staged (basis (hidden loose)) :=
  outside_stage (P := loose) ⟨(1 : ℕ), admitted Nat.zero_ne_one⟩ minimal invisible same_heap

theorem no_packet {Z : sig.Ty} (q : WitnessPackets.Packet ℕ [] Loc Z) : ¬ q.Covers loose := by
  apply outside_packets (P := loose) (γ := ()) ⟨(1 : ℕ), admitted Nat.zero_ne_one⟩ minimal invisible _ q
  intro y h
  have e : (1 : ℕ) = y := (single_inj h.2).1
  subst y
  change supp (𝔸 := ℕ) (1 : ℕ) ⊆ (Heap.single (1 : ℕ) (.num 0)).dom
  rw [supp_name, Heap.single_dom]

theorem every_key {Z : sig.Ty} {Q : Assn I [Loc, Z]}
    (e : Exposes Q loose) (c : (hidden loose).Entails ((hidden Q).star .top)) :
    remainder Q = hidden loose := by
  apply irreducible one minimal invisible _ e c
  intro γ x w _
  left
  rintro y ⟨ne, h⟩ sub
  change w = Heap.single (y : ℕ) (.num 0) at h
  change supp (𝔸 := ℕ) (x : ℕ) ⊆ supp ((γ, (y : ℕ)), w) at sub
  rw [h, supp_prod, supp_prod, supp_name, supp_name, supp_punit, Heap.supp_single, Val.supp_num,
    Finset.empty_union] at sub
  change {x} ⊆ ({y} ∪ {y} : Finset ℕ) at sub
  rw [Finset.union_self] at sub
  exact ne (Finset.mem_singleton.mp (sub (Finset.mem_singleton_self _)))

theorem no_view : ¬ HasView loose := by
  rintro ⟨_, Q, f, g, e, c⟩
  have empty := (remainder_empty_iff Q).mpr ⟨f, g⟩
  rw [every_key e c] at empty
  exact empty ((), (0 : ℕ)) ⟨(1 : ℕ), admitted Nat.zero_ne_one⟩

end SSA.WitnessViews.Unlinked.Proofs
