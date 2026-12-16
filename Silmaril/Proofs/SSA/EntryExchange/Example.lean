module

public import Silmaril.SSA.EntryExchange.Example.Defs
public import Silmaril.SSA.RecordBasis.Example.Thms

/-! Neither dispatch, argument recovery nor a packet can handle these inputs directly. -/

public section
namespace SSA.EntryExchange.Example.Proofs

open Ref Nom SSA.Std RecordBasis RecordSaturation SepAlg
open scoped ProdAlg

private theorem room (n : ℕ) : Capacity [.z] (side n) := by
  apply (Capacity.single_iff .z).2
  rintro ⟨_, k⟩ x _ ⟨_, b, r, _, rfl⟩
  refine ⟨.num r, ?_, .inr ⟨Finset.empty_subset _, ?_⟩⟩
  · rw [Std.val_var_z]; simp [two, Heap.set_val]
  · change (supp (𝔸 := ℕ) (x : ℕ) \ _).card ≤ 1
    rw [supp_name]
    exact Finset.card_le_card Finset.sdiff_subset

theorem binary_room (m n : ℕ) : Capacity [.z] ((side m).or (side n)) :=
  fun γ x w h => h.elim (room m γ x w) (room n γ x w)

theorem hidden_room : Capacity [.z] (hidden family) := by
  rintro γ x w ⟨_, n, _, hp⟩
  exact room n γ x w hp

private theorem hidden_mem {δ : (model ℕ).env [Loc, Loc]} {w : Heap ℕ} {n : ℕ}
    (h : w ∈ (side n).sat δ) : w ∈ (hidden family).sat δ :=
  ⟨Val.num n, n, rfl, h⟩

private theorem size {δ : (model ℕ).env [Loc, Loc]} {w : Heap ℕ}
    (h : w ∈ (hidden family).sat δ) : w.dom.card = 2 := by
  obtain ⟨_, _, _, _, b, r, ne, rfl⟩ := h
  simp [two, Ne.symm ne]

private theorem minimal : Antichain (hidden family) := by
  intro δ p f w hp hw j
  have a := size hw
  rw [Heap.join_dom j, Finset.card_union_of_disjoint j.1, size hp] at a
  have empty : f.dom = ∅ := Finset.card_eq_zero.mp (by omega)
  apply Heap.ext_val
  funext k
  exact Heap.val_eq_none (by simp [empty])

private theorem compatible {k b c : ℕ} (hb : b ≠ k) (hc : c ≠ k) (bc : b ≠ c) (r m n : ℕ) :
    Compatible (two k b r m) (two k c r n) := by
  let p := Heap.single b (.num m)
  let q := Heap.single c (.num n)
  have j : Join p q (Heap.union p q) := ⟨by simp [p, q, bc], rfl⟩
  exact ⟨(Heap.union p q).set k (.num r), q, p,
    join_comm (Heap.join_set j (by simp [q, hc.symm]) _),
    join_comm (Heap.join_set (join_comm j) (by simp [p, hb.symm]) _)⟩

private theorem fresh_pair (a b : ℕ) : a + b + 1 ≠ a ∧ a + b + 1 ≠ b := by omega

private theorem conflict {m n : ℕ} {δ : (model ℕ).env [Loc, Loc]} {p : Heap ℕ}
    (h : p ∈ (side m).sat δ) : ∃ q ∈ (side n).sat δ, Compatible p q := by
  obtain ⟨_, b, r, ne, rfl⟩ := h
  let k : ℕ := δ.1.2
  let c := k + b + 1
  have a : c ≠ k := (fresh_pair k b).1
  have t : b ≠ c := (fresh_pair k b).2.symm
  exact ⟨_, ⟨by assumption, c, r, a, rfl⟩, compatible ne a t r m n⟩

private theorem absent {γ : (model ℕ).env [Loc]} {x : (model ℕ).ty Loc}
    (h : x ≠ γ.2) : ¬ supp (𝔸 := ℕ) x ⊆ supp γ := by
  obtain ⟨u, k⟩ := γ
  change ¬ supp (𝔸 := ℕ) (x : ℕ) ⊆ supp (u, (k : ℕ))
  rw [supp_prod, supp_punit, supp_name, supp_name]
  simpa using h

theorem reduced {m n : ℕ} (ne : m ≠ n) : Reduced (side m) (side n) := by
  constructor
  · exact fun δ p f w h g j => minimal δ p f w (h.elim hidden_mem hidden_mem) (g.elim hidden_mem hidden_mem) j
  · intro δ
    apply Set.disjoint_left.mpr
    rintro w ⟨_, b, r, hb, rfl⟩ ⟨_, c, r', _, eq⟩
    have v := congrArg (fun w : Heap ℕ => w.val b) eq
    simp only [two, Heap.set_val, ite_eq_right hb, single_val_self, Heap.single_val] at v
    split at v
    · exact ne (Val.num.inj (Option.some.inj v))
    · contradiction
  · rintro ⟨γ, x⟩ ⟨_, p | q⟩
    · exact absent p.1
    · exact absent q.1
  · intro δ w h
    rcases h with p | q
    · exact ⟨.inl p, w, ⟨p, conflict p⟩, .refl⟩
    · obtain ⟨t, p, u, f, g, j, i⟩ := conflict (n := m) q
      have c : Compatible t w := ⟨u, g, f, i, j⟩
      exact ⟨.inr q, t, ⟨p, w, q, c⟩, .single ⟨.inl p, .inr q, c⟩⟩
  · rintro ⟨γ, x⟩ w h
    let y := (x : ℕ) + (γ.2 : ℕ) + 1
    have i : y ≠ x := (fresh_pair x γ.2).1
    have j : y ≠ γ.2 := (fresh_pair x γ.2).2
    have g : w ∈ ((side m).or (side n)).sat (γ, y) :=
      h.imp (fun p => ⟨j, p.2⟩) (fun q => ⟨j, q.2⟩)
    exact ⟨h, w, ⟨h, y, i, w, g, w, emp, emp, join_comm (join_emp w), join_comm (join_emp w)⟩, .refl⟩

theorem populated (m : ℕ) : two 0 2 7 m ∈ (side m).sat (((), 0), 1) :=
  ⟨by decide, 2, 7, by decide, rfl⟩

theorem no_recovery : ¬ ∀ γ, ((hidden family).fam γ).Functional := by
  intro h
  have j := join_comm (join_emp (two 0 2 7 0))
  have b : two 0 2 7 0 ∈ (side 0).sat (((), 0), 2) := ⟨by decide, 2, 7, by decide, rfl⟩
  exact (show (1 : ℕ) ≠ 2 by decide) (h ((), 0) j j (hidden_mem (populated 0)) (hidden_mem b))

theorem no_packet {Z : sig.Ty} (q : WitnessPackets.Packet ℕ [Loc] Loc Z) : ¬q.Covers family := by
  intro c
  let w := two 0 2 7 0
  have a : w ∈ (basis (hidden family)).sat (((), 0), 1) := by
    have hw := hidden_mem (populated 0)
    refine ⟨hw, ?_⟩
    rintro ⟨p, f, hp, ⟨_, ne⟩, j⟩
    exact ne (minimal _ p f w hp hw j)
  rcases WitnessPackets.packet_bound c ((), 0) 1 with seen | spare
  · obtain ⟨y, ⟨n, rfl, h⟩, v⟩ := seen a
    change supp (𝔸 := ℕ) (1 : ℕ) ⊆ supp (((), (0 : ℕ)), (Val.num n : Val ℕ)) at v
    rw [supp_prod, Val.supp_num, Finset.union_empty] at v
    exact absent h.1 v
  · obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset (supp (𝔸 := ℕ) (((), (0 : ℕ)), (1 : ℕ)) ∪ w.dom)
    obtain ⟨y, g, n, rfl, _⟩ := spare w a k hk
    change k ∈ supp (Val.num n : Val ℕ) at g
    simp [Val.supp_num] at g

theorem empty_limit : ¬ Staged (core (RecordBasis.Example.cell 0) (RecordBasis.Example.cell 1)) := by
  have r := RecordBasis.Example.cells_reduced Nat.zero_ne_one
  rw [core_eq r]
  let w := Heap.single 2 (.num 0 : Val ℕ)
  have h (x : ℕ) : w ∈ ((RecordBasis.Example.cell 0).or (RecordBasis.Example.cell 1)).sat ((), x) := .inl ⟨2, rfl⟩
  intro f
  cases f with
  | visible g => exact r.missing ((), 0) ⟨w, h 0⟩ (g ((), 0) (h 0))
  | recover g =>
    have j := join_comm (join_emp w)
    exact Nat.zero_ne_one (g () j j (h 0) (h 1))
  | step e _ _ => cases e.slot

end SSA.EntryExchange.Example.Proofs
