module

public import Silmaril.SSA.FairPools.Defs
import Silmaril.Proofs.SSA.FairPools.Scheduling
import Silmaril.Proofs.SSA.FairPools.Realization

/-!
# Extending a finite history

New proofs for Neel Krishnaswami's *ssa-v2*, fork plan §4. The
progress argument uses his turn classification and fresh representatives.
-/

public section
universe u
namespace SSA.FairPools.Proofs
open Nom

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W X : Type u}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W] [Nominal A X]
  {M : Machine A S W} {s : St A S X} {w : W} {m : Mode} {c d e : St A S X × W}
  {i : Thr A} {B K : Finset A} {l l' : List (Finset (Thr A) × Thr A)}

theorem join_history (hc : History M c l B d) (hd : History M d l' K e) :
    History M c (l ++ l') (B ∪ K) e := by
  induction hc with
  | nil => simpa using hd
  | cons r _ ih =>
    rw [List.cons_append, Finset.union_assoc]
    exact .cons r (ih hd)

private theorem advances (h : ¬ CanStop M (s,w)) (hi : i ∈ s.enabled) :
    ∃ B d, Round M (s,w) i B d := by
  obtain ⟨t, ht, he⟩ := St.mem_enabled.1 hi
  rcases Machine.turn_cases M w ht he with
    ⟨rfl, _⟩ | ⟨k, v, κ, rfl, r⟩ | ⟨f, r, _⟩ | ⟨s', r, _⟩ | ⟨_, hf⟩
  · exact (h (.inr (.inr (.inr ⟨i, ht⟩)))).elim
  · cases hr : M.step ⟨k, v⟩ w with
    | none => exact (h (.inr (.inl (.base ht hr)))).elim
    | some O =>
      have ho : O.Nonempty := by
        by_contra hem
        rw [Set.not_nonempty_iff_eq_empty.1 hem] at hr
        exact h (.inr (.inr (.inl (.inr ⟨i, k, v, κ, ht, hr⟩))))
      obtain ⟨o, ho⟩ := ho
      obtain ⟨D, ⟨b, w'⟩, rfl, ha⟩ := Res.exists_rep_disjoint o (supp s ∪ supp w)
      let B := D ∩ supp (b,w')
      have hB : Disjoint B (supp s) := ha.mono Finset.inter_subset_left Finset.subset_union_left
      have hA : M.ActStep ⟨k, v⟩ w B b w' := ⟨O, hr,
        (Res.mk_inter_supp D (b,w')).symm ▸ ho, Finset.inter_subset_right,
        ha.mono Finset.inter_subset_left Finset.subset_union_right⟩
      have hv := avoids_turn ht hB
      refine ⟨B, (s.setTree i (κ b),w'), hi, hB, ?_⟩
      rw [r] at hv ⊢
      exact Machine.exits_node_ret.2 ⟨b, hA, hv, rfl⟩
  · obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (supp (𝔸 := A) s ∪ supp w)
    have hB := Finset.disjoint_singleton_left.2 (fun h' => ha (Finset.mem_union_left _ h'))
    have hv := avoids_turn ht hB
    refine ⟨{a}, (f a, w), hi, hB, ?_⟩
    rw [r] at hv ⊢
    exact Machine.exits_node_ret.2 ⟨a, Machine.fresh_act (fun h' => ha (Finset.mem_union_right _ h')),
      hv, rfl⟩
  · refine ⟨∅, (s', w), hi, Finset.disjoint_empty_left _, ?_⟩
    rw [r]
    exact .ret _ _
  · exact (h (.inr (.inl hf))).elim

/-- If no finite extension can stop, always reset to the current time.
Store the set of ids seen up to the current turn. -/
theorem extension (M : Machine A S W) (c : St A S X × W) :
    (∃ l B d, History M c l B d ∧ CanStop M d) ∨ FairPath M .strong c := by
  classical
  by_cases h : ∃ l B d, History M c l B d ∧ CanStop M d
  · exact .inl h
  right
  let C := {d : St A S X × W // ∃ l B, History M c l B d}
  have more (d : C) (z : Thr A → ℕ) :
      ∃ i, Least d.1.1.enabled z i ∧ ∃ e : C, ∃ B, Round M d.1 i B e.1 := by
    obtain ⟨l, B, hr⟩ := d.2
    have hn : ¬ CanStop M d.1 := fun hh => h ⟨l, B, d.1, hr, hh⟩
    have hem : d.1.1.enabled.Nonempty := by
      by_contra ht
      exact hn (.inr (.inr (.inl (.inl
        ⟨fun hx => hn (.inl hx), fun i he => ht ⟨i, St.mem_enabled.2 he⟩⟩))))
    obtain ⟨i, hi, hm⟩ := Finset.exists_min_image _ z hem
    obtain ⟨J, e, he⟩ := advances hn hi
    exact ⟨i, ⟨hi, hm⟩, ⟨e, _, _, join_history hr (.cons he (.nil _))⟩, J, he⟩
  choose a ha e he using more
  let f : ℕ → C × Finset (Thr A) × (Thr A → ℕ) :=
    Nat.rec (⟨c, _, _, .nil _⟩, ∅, fun _ => 0) fun n x =>
      let seen := x.2.1 ∪ x.1.1.1.enabled
      (e x.1 x.2.2, seen, update seen n x.2.2 (a x.1 x.2.2) (fun _ => 0))
  let p := fun n => (f n).1.1
  let pick := fun n => a (f n).1 (f n).2.2
  let E := fun n => (p n).1.enabled
  have seen (n : ℕ) : (Finset.range n).biUnion E = (f n).2.1 := by
    induction n with
    | zero => simp [f]
    | succ n ih =>
      rw [Finset.range_add_one, Finset.biUnion_insert, ih, Finset.union_comm]
  refine ⟨p, pick, ⟨rfl, fun n => he (f n).1 (f n).2.2⟩, scheduled_fair (m := .strong) ?_⟩
  refine ⟨fun n => (f n).2.2, fun n => ⟨ha _ _, fun _ => 0, ?_⟩⟩
  change _ = update ((Finset.range (n+1)).biUnion E) _ _ _ _
  rw [seen]

private def cons {α : Type*} (x : α) (f : ℕ → α) : ℕ → α
  | 0 => x
  | n+1 => f n

private theorem prepend (hr : History M c l B d) (hp : FairPath M .strong d) :
    ∃ p a, Path M c p a ∧ Strong (fun n i => i ∈ (p n).1.enabled) a ∧ p l.length = d ∧
      ∀ n (hn : n < l.length), l[n] = ((p n).1.enabled, a n) := by
  induction hr with
  | nil =>
    obtain ⟨p, a, r, fair⟩ := hp
    exact ⟨p, a, r, fair, r.1, by simp⟩
  | @cons c d e i B K l h _ ih =>
    obtain ⟨p, a, ⟨eq, r⟩, fair, hd, hx⟩ := ih hp
    refine ⟨cons c p, cons i a, ⟨rfl, ?_⟩, ?_, hd, ?_⟩
    · intro n
      cases n with
      | zero => exact ⟨B, show Round M c i B (p 0) from eq.symm ▸ h⟩
      | succ n => exact r n
    · intro j hj n
      have hh : Often (fun k => j ∈ (p k).1.enabled) := by
        intro t
        obtain ⟨_ | k, hk, he⟩ := hj (t+1)
        · omega
        · exact ⟨k, by omega, he⟩
      obtain ⟨k, hk, ha⟩ := fair j hh n
      exact ⟨k+1, by omega, ha⟩
    · intro n hn
      cases n with
      | zero => rfl
      | succ n => exact hx n (Nat.lt_of_succ_lt_succ hn)

theorem extend_history (h : History M c l B d) :
    (∃ xs K e, History M d xs K e ∧ CanStop M e) ∨
      ∃ p a, Path M c p a ∧ Scheduled .strong (fun n => (p n).1.enabled) a ∧
        p l.length = d ∧ ∀ n (hn : n < l.length), l[n] = ((p n).1.enabled, a n) := by
  rcases extension M d with h | hf
  · exact .inl h
  obtain ⟨p, a, r, fair, hd, hx⟩ := prepend h hf
  exact .inr ⟨p, a, r, fair_scheduled (fun n => (r.2 n).choose_spec.1) fair, hd, hx⟩

end SSA.FairPools.Proofs
