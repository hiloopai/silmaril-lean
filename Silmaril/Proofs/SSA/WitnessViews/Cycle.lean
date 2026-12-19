module

public import Silmaril.SSA.WitnessViews.Examples.Defs
public import Silmaril.SSA.WitnessPackets.Examples

/-! # Comparing packets and observations on linked heaps

Independent extension of **Neel Krishnaswami**’s *ssa-v2* base label equations.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/witness-views.md`.
-/

public section

namespace SSA.WitnessViews.Proofs

open Ref Nom SSA.Std RecordBasis RecordSaturation
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A Y : sig.Ty}

theorem basis_of_antichain {H : Assn (model N) Γ} (a : Antichain H) : basis H = H := by
  apply Assn.ext
  intro δ
  ext w
  exact ⟨fun h => h.1, fun h => ⟨h, fun ⟨_, _, b, ⟨_, n⟩, j⟩ => n (a δ _ _ _ b h j)⟩⟩

theorem outside_stage {P : Assn (model N) [A, Y]} {x : (model N).ty A} {w : Heap N}
    (p : w ∈ (hidden P).sat ((), x)) (m : Antichain (hidden P)) (i : (visible P).Entails .bot)
    (a : (hidden P).Entails (ambiguous (hidden P))) : ¬ EntryExchange.Staged (basis (hidden P)) := by
  rw [basis_of_antichain m]
  intro s
  cases s with
  | visible h =>
    have hs : supp (𝔸 := N) x ⊆ supp (𝔸 := N) () := h ((), x) p
    obtain ⟨y, hy⟩ := p
    have h' : supp (𝔸 := N) x ⊆ supp ((), y) := by
      rw [supp_prod]
      exact hs.trans Finset.subset_union_left
    exact i (((), y), x) ⟨hy, h'⟩
  | recover f =>
    obtain ⟨_, z, n, _, q, _, _, _, j, k⟩ := a _ p
    exact n (f () k j q p)
  | step e _ _ => cases e.slot

theorem outside_packets {P : Assn (model N) (A :: Y :: Γ)}
    {x : (model N).ty A} {w : Heap N} {γ : (model N).env Γ}
    (p : w ∈ (hidden P).sat (γ, x)) (m : Antichain (hidden P)) (i : (visible P).Entails .bot)
    (owned : ∀ y, w ∈ P.sat ((γ, y), x) → supp (𝔸 := N) y ⊆ w.dom)
    {Z} (q : WitnessPackets.Packet N Γ A Z) : ¬ q.Covers P := by
  intro c
  have t : w ∈ (basis (hidden P)).sat (γ, x) := by rwa [basis_of_antichain m]
  rcases WitnessPackets.packet_bound c γ x with h | h
  · obtain ⟨y, a⟩ := h t
    exact i _ a
  · obtain ⟨k, n⟩ := Infinite.exists_notMem_finset (supp (γ, x) ∪ w.dom)
    obtain ⟨y, s, a⟩ := h w t k n
    exact n (Finset.mem_union_right _ (owned y a s))

theorem no_packet_view : ¬ HasView WitnessPackets.Example.tagged := by
  intro h
  have p : Heap.single (1 : ℕ) (.num 0) ∈
      (basis (hidden WitnessPackets.Example.tagged)).sat ((), (0 : ℕ)) := by
    rw [WitnessPackets.Example.hidden_tagged, basis_of_antichain
      (RecordBasis.Example.cells_reduced Nat.zero_ne_one).antichain]
    exact .inl ⟨1, rfl⟩
  obtain ⟨y, q, s⟩ := view_bound h p
  have v : Heap.single (1 : ℕ) (.num 0) ∈
      (visible WitnessPackets.Example.tagged).sat (((), y), (0 : ℕ)) := by
    refine ⟨q, ?_⟩
    change supp (𝔸 := ℕ) (0 : ℕ) ⊆ supp ((), y)
    change supp (𝔸 := ℕ) (0 : ℕ) ⊆ supp (((), y), Heap.single (1 : ℕ) (.num 0)) at s
    rw [supp_name, Finset.singleton_subset_iff] at s ⊢
    rw [supp_prod, Heap.supp_single, Val.supp_num] at s
    exact (Finset.mem_union.mp s).resolve_right (fun e => Nat.zero_ne_one (Finset.mem_singleton.mp e))
  rw [WitnessPackets.Example.invisible] at v
  exact v

end SSA.WitnessViews.Proofs

namespace SSA.WitnessViews.Cycle.Proofs

open Ref Nom SSA.Std SepAlg RecordBasis RecordSaturation
open SSA.WitnessViews.Proofs

theorem reverse {x y : ℕ} (h : x ≠ y) : heap y x = heap x y :=
  Heap.union_comm (by simp [Heap.single_dom, Ne.symm h])

theorem at_left (x y : ℕ) : (heap x y).val x = some (.name y) := by
  change ((Heap.single x (.name y)).val x).or _ = _
  rw [Heap.single_val, ite_eq_left rfl]
  rfl

theorem at_right {x y : ℕ} (h : x ≠ y) : (heap x y).val y = some (.name x) := by
  rw [← reverse h, at_left]

theorem backward : Reads edge :=
  BaseRecordEquality.recover_from_cell (fun δ => δ.2) Val.name (fun _ _ e => Val.name.inj e)
    (fun _ _ _ h => h.2.symm ▸ at_right h.1)

theorem forward : Reads (WitnessPackets.swap edge) :=
  BaseRecordEquality.recover_from_cell (fun δ => δ.2) Val.name (fun _ _ e => Val.name.inj e)
    (fun δ y _ h => h.2.symm ▸ at_left δ.2 y)

theorem admitted {x y : ℕ} (ne : x ≠ y) : heap x y ∈ edge.sat (((), y), x) := ⟨ne, rfl⟩

theorem one : OneOrbit edge := by
  intro γ x w y z h g
  have e := forward (γ, x) (join_comm (join_emp w)) (join_comm (join_emp w)) h g
  exact ⟨1, one_smul _ _, one_smul _ _, one_smul _ _, (one_smul _ _).trans e⟩

theorem minimal : Antichain (hidden edge) := by
  rintro ⟨γ, x⟩ p v w ⟨y, h⟩ ⟨z, g⟩ j
  have e := forward (γ, x) (join_comm j) (join_comm (join_emp w)) h g
  subst z
  have same : p = w := h.2.trans g.2.symm
  subst p
  exact join_cancel (join_comm j) (join_comm (join_emp w))

theorem same_heap : (hidden edge).Entails (ambiguous (hidden edge)) := by
  rintro ⟨γ, x⟩ w ⟨y, h, rfl⟩
  refine ⟨⟨y, h, rfl⟩, y, Ne.symm h, heap x y,
    ⟨x, Ne.symm h, (reverse h).symm⟩, heap x y, emp, emp, ?_, ?_⟩ <;>
    exact join_comm (join_emp _)

theorem invisible : (visible edge).Entails .bot := by
  rintro ⟨⟨γ, y⟩, x⟩ w ⟨h, s⟩
  change supp (𝔸 := ℕ) (x : ℕ) ⊆ supp (γ, (y : ℕ)) at s
  rw [supp_prod, supp_name, supp_name, supp_punit, Finset.empty_union] at s
  exact h.1 (Finset.mem_singleton.mp (s (Finset.mem_singleton_self _)))

theorem no_recovery : ¬ Reads (hidden edge) := by
  intro f
  have p : heap 0 1 ∈ (hidden edge).sat ((), (0 : ℕ)) := ⟨1, admitted Nat.zero_ne_one⟩
  obtain ⟨_, z, ne, _, q, _, _, _, a, b⟩ := same_heap _ p
  exact ne (f () b a q p)

theorem no_stage : ¬ EntryExchange.Staged (basis (hidden edge)) :=
  outside_stage (P := edge) ⟨(1 : ℕ), admitted Nat.zero_ne_one⟩ minimal invisible same_heap

theorem owned {w : Heap ℕ} {x y : ℕ} (p : w ∈ edge.sat (((), y), x)) :
    supp (𝔸 := ℕ) y ⊆ w.dom := by
  change x ≠ y ∧ w = heap x y at p
  rw [p.2, supp_name, Finset.singleton_subset_iff]
  exact ((heap x y).hdom y).mpr (by rw [at_right p.1]; exact Option.some_ne_none _)

theorem no_packet {Z : sig.Ty} (q : WitnessPackets.Packet ℕ [] Loc Z) : ¬ q.Covers edge :=
  outside_packets (P := edge) (γ := ()) ⟨(1 : ℕ), admitted Nat.zero_ne_one⟩ minimal invisible
    (fun _ h => owned h) q

/-- Even with all four ambiguity properties the restricted domain can be empty. -/
theorem discarded : (retain edge).Entails .bot := by
  rintro ⟨⟨γ, _⟩, _⟩ _ ⟨_, _, w, ⟨x, b⟩, _⟩
  have empty := (remainder_empty_iff edge).mpr ⟨backward, forward⟩
  apply empty (γ, x) (a := w)
  refine ⟨?_, w, b, .refl⟩
  rcases b with ⟨y, h, _⟩ | ⟨y, h, _⟩ <;> exact ⟨y, h⟩

theorem hasView : HasView edge :=
  ⟨Loc, edge, backward, forward, fun γ z _ _ p => ⟨z, p, by rw [supp_prod]; exact Finset.subset_union_right⟩,
    fun _ w h => ⟨w, emp, h, trivial, join_emp w⟩⟩

theorem hide {l : sig.LTy} {L : LTyR I [] l} {t u : RTm I [] l (.lab (.arr Loc))}
    (d : EqAt L.wk t.wk u.wk edge) : EqAt L t u (hidden edge) := ex_arrow d hasView

end SSA.WitnessViews.Cycle.Proofs
