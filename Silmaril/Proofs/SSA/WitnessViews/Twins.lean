module

public import Silmaril.Proofs.SSA.WitnessViews.Cycle

/-! # Two symmetric witnesses

Independent extension of **Neel Krishnaswami**’s *ssa-v2* base label equations.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/witness-views.md`.
-/

public section

namespace SSA.WitnessViews.Twins.Proofs

open Ref Nom SSA.Std SepAlg RecordBasis RecordSaturation
open Cycle (Loc I)
open SSA.WitnessViews.Proofs

private theorem reverse {x y z : ℕ} (h : y ≠ z) : pairHeap x z y = pairHeap x y z :=
  Heap.union_comm (by simp [Heap.single_dom, Ne.symm h])

theorem admitted : pairHeap 0 1 2 ∈ pairInput.sat (((), (1 : ℕ)), (0 : ℕ)) ∧
    pairHeap 0 1 2 ∈ pairInput.sat (((), (2 : ℕ)), (0 : ℕ)) :=
  ⟨⟨2, by decide, by decide, by decide, rfl⟩, ⟨1, by decide, by decide, by decide, reverse (by decide)⟩⟩

private theorem keys (x y z : ℕ) : (pairHeap x y z).dom = {y, z} := by
  change (Heap.single y (.name x)).dom ∪ (Heap.single z (.name x)).dom = _
  rw [Heap.single_dom, Heap.single_dom, Finset.singleton_union]

theorem stored {x y : ℕ} {w : Heap ℕ} (p : w ∈ pairInput.sat (((), y), x)) :
    w.val y = some (.name x) := by
  obtain ⟨z, _, _, _, rfl⟩ := p
  change ((Heap.single y (.name x)).val y).or _ = _
  rw [Heap.single_val, ite_eq_left rfl]
  rfl

theorem fixed_witness : Reads pairInput :=
  BaseRecordEquality.recover_from_cell (fun δ => δ.2) Val.name (fun _ _ e => Val.name.inj e)
    (fun _ _ _ h => stored h)

theorem one : OneOrbit pairInput := by
  intro γ x w y v h g
  change ℕ at x y v
  by_cases e : y = v
  · exact ⟨1, one_smul .., one_smul .., one_smul .., (one_smul ..).trans e⟩
  obtain ⟨z, hx, hz, hy, rfl⟩ := h
  have hv : v ∈ (pairHeap x y z).dom := by
    apply (Heap.hdom _ _).mpr
    rw [stored g]
    exact Option.some_ne_none _
  rw [keys, Finset.mem_insert, Finset.mem_singleton] at hv
  have eq := hv.resolve_left (Ne.symm e)
  subst v
  let π := FinPerm.swap y z
  have fix : π x = x := FinPerm.swap_apply_of_ne_of_ne hx hz
  refine ⟨π, rfl, fix, ?_, FinPerm.swap_apply_left ..⟩
  change π • pairHeap x y z = pairHeap x y z
  have s : π • pairHeap x y z = pairHeap (π x) (π y) (π z) := by
    simp only [pairHeap, Heap.smul_union, Heap.smul_single, Val.smul_name]
  rw [s, fix, show π y = z from FinPerm.swap_apply_left ..,
    show π z = y from FinPerm.swap_apply_right ..]
  exact reverse hy

theorem minimal : Antichain (hidden pairInput) := by
  have size : ∀ δ w, w ∈ (hidden pairInput).sat δ → w.dom.card = 2 := by
    rintro ⟨γ, x⟩ w ⟨y, z, _, _, h, rfl⟩
    change (pairHeap x y z).dom.card = 2
    rw [keys]
    exact Finset.card_pair h
  intro δ p f w hp hw j
  have card := size δ w hw
  rw [Heap.join_dom j, Finset.card_union_of_disjoint j.1, size δ p hp] at card
  have z : f.dom = ∅ := Finset.card_eq_zero.mp (Nat.add_left_cancel (n := 2) (m := f.dom.card) (k := 0) card)
  apply Heap.ext_val
  funext a
  change f.val a = none
  by_contra h
  have a' := (f.hdom a).mpr h
  simp [z] at a'

theorem invisible : (visible pairInput).Entails .bot := by
  rintro ⟨⟨γ, y⟩, x⟩ w ⟨⟨z, h, _⟩, s⟩
  change supp (𝔸 := ℕ) (x : ℕ) ⊆ supp (γ, (y : ℕ)) at s
  rw [supp_prod, supp_name, supp_name, supp_punit, Finset.empty_union] at s
  exact h (Finset.mem_singleton.mp (s (Finset.mem_singleton_self _)))

theorem ambiguous_inputs : (hidden pairInput).Entails (ambiguous (hidden pairInput)) := by
  rintro ⟨γ, x⟩ w h
  apply ambiguous_of_disjoint h
  · rw [supp_punit]
    exact Finset.disjoint_empty_right _
  · change ¬ supp (𝔸 := ℕ) (x : ℕ) ⊆ supp γ
    rw [supp_name, supp_punit]
    simp

theorem unchanged : retain pairInput = pairInput := by
  apply Assn.ext
  rintro ⟨⟨γ, y⟩, x⟩
  ext w
  refine ⟨fun h => h.1, fun h => ⟨h, ⟨x, y, h⟩, w, ⟨x, .inr ⟨y, h, ?_⟩⟩, .refl⟩⟩
  obtain ⟨z, b, c, d, e⟩ := h
  exact ⟨z, Ne.symm d, w, ⟨y, c, b, Ne.symm d, e.trans (reverse d).symm⟩, w, emp, emp,
    join_comm (join_emp w), join_comm (join_emp w)⟩

theorem no_stage : ¬ EntryExchange.Staged (basis (hidden pairInput)) :=
  outside_stage (P := pairInput) ⟨(1 : ℕ), admitted.1⟩ minimal invisible ambiguous_inputs

theorem no_packet {Z : sig.Ty} (q : WitnessPackets.Packet ℕ [] Loc Z) : ¬ q.Covers pairInput := by
  apply outside_packets (P := pairInput) (γ := ()) ⟨(1 : ℕ), admitted.1⟩ minimal invisible _ q
  intro y h
  change supp (𝔸 := ℕ) (y : ℕ) ⊆ (pairHeap 0 1 2).dom
  rw [supp_name, Finset.singleton_subset_iff]
  exact ((pairHeap 0 1 2).hdom _).mpr (by rw [stored h]; exact Option.some_ne_none _)

theorem every_key {Z : sig.Ty} {Q : Assn I [Loc, Z]}
    (e : Exposes Q pairInput) (c : (hidden pairInput).Entails ((hidden Q).star .top)) :
    remainder Q = hidden pairInput := by
  apply irreducible one minimal invisible _ e c
  rintro γ x w ⟨y, z, b, d, n, r⟩
  right
  have dj : Disjoint w.dom (supp (𝔸 := ℕ) γ) := by
    rw [supp_punit]
    exact Finset.disjoint_empty_right _
  refine ⟨dj, y, z, ⟨z, b, d, n, r⟩, ⟨y, d, b, Ne.symm n, r.trans (reverse n).symm⟩, ?_⟩
  change supp (𝔸 := ℕ) (y : ℕ) ∩ supp (𝔸 := ℕ) (z : ℕ) ⊆ supp γ
  rw [supp_name, supp_name]
  intro a ha
  obtain ⟨h, k⟩ := Finset.mem_inter.mp ha
  exact (n ((Finset.mem_singleton.mp h).symm.trans (Finset.mem_singleton.mp k))).elim

theorem no_view : ¬ HasView pairInput := by
  rintro ⟨_, Q, f, g, e, c⟩
  have empty := (remainder_empty_iff Q).mpr ⟨f, g⟩
  rw [every_key e c] at empty
  exact empty ((), (0 : ℕ)) ⟨(1 : ℕ), admitted.1⟩

end SSA.WitnessViews.Twins.Proofs
