module

public import Silmaril.SSA.FairPools.Defs

/-!
# Finite competition for a fixed deadline

New proofs for Neel Krishnaswami's *ssa-v2*, fork plan §4.2.
There need not be a finite set containing all the threads of the run.
-/

public section

namespace SSA.FairPools.Proofs

variable {ι : Type*} [DecidableEq ι] {P E : ℕ → Finset ι} {a : ℕ → ι}

theorem mem_tracked {i : ι} {n : ℕ} (m : Mode) (h : i ∈ E n) : i ∈ tracked m E n := by
  cases m
  · exact h
  · exact Finset.mem_biUnion.2 ⟨n, Finset.mem_range.2 (by omega), h⟩

/-- After time `D`, the set of competitors with deadline at most `D`
can only shrink. Each selection from this finite set consumes an element. -/
private theorem no_bounded_picks (z : ℕ → ι → ℤ)
    (hp : ∀ n, a n ∈ P n)
    (hz : ∀ n i, i ∈ P (n + 1) → z (n + 1) i < (n + 1 : ℕ) →
      i ∈ P n ∧ i ≠ a n ∧ z n i ≤ z (n + 1) i)
    (D : ℤ) (hf : Often fun n => z n (a n) ≤ D) : False := by
  let low n := (P n).filter fun i => z n i ≤ D
  have shrink (n : ℕ) (hn : D.toNat ≤ n) : low (n + 1) ⊆ (low n).erase (a n) := by
    intro i hi
    obtain ⟨hP, hD⟩ := Finset.mem_filter.1 hi
    obtain ⟨h, he, hd⟩ := hz n i hP (by omega)
    exact Finset.mem_erase.2 ⟨he, Finset.mem_filter.2 ⟨h, hd.trans hD⟩⟩
  have mono (n k : ℕ) (hn : D.toNat ≤ n) (hk : n ≤ k) : low k ⊆ low n := by
    induction k, hk using Nat.le_induction with
    | base => exact subset_rfl
    | succ k hk ih => exact ((shrink k (hn.trans hk)).trans (Finset.erase_subset _ _)).trans ih
  classical
  have hex : ∃ b, ∃ n, D.toNat ≤ n ∧ (low n).card = b := ⟨_, D.toNat, le_rfl, rfl⟩
  obtain ⟨n, hn, he⟩ := Nat.find_spec hex
  obtain ⟨k, hk, hd⟩ := hf n
  have ht : a k ∈ low k := Finset.mem_filter.2 ⟨hp k, hd⟩
  have h₁ := Finset.card_le_card (shrink k (hn.trans hk))
  have h₂ := Finset.card_erase_lt_of_mem ht
  have h₃ := Finset.card_le_card (mono n k hn hk)
  exact Nat.find_min hex (show (low (k+1)).card < Nat.find hex by omega) ⟨k+1, by omega, rfl⟩

theorem scheduled_fair {m : Mode} (hs : Scheduled m E a) :
    m.fair (fun n i => i ∈ E n) a := by
  obtain ⟨d, hd⟩ := hs
  have noLow (D : ℕ) : ¬ Often (fun n => d n (a n) ≤ D) := by
    intro h
    refine no_bounded_picks (P := tracked m E) (fun n i => (d n i : ℤ))
      (fun n => mem_tracked m (hd n).1.1) ?_ D (fun n => ?_)
    · intro n i _ hi
      obtain ⟨r, hr⟩ := (hd n).2
      rw [hr, update] at hi ⊢
      split at hi
      · rename_i hx
        exact ⟨hx.1, hx.2, by rw [ite_eq_left hx]⟩
      · omega
    · obtain ⟨k, hk, ht⟩ := h n
      exact ⟨k, hk, by exact_mod_cast ht⟩
  have serve (i : ι) (n : ℕ) (hl : ∀ k, n ≤ k → i ∈ tracked m E k)
      (he : Often fun k => i ∈ E k) : ∃ k, n ≤ k ∧ a k = i := by
    by_contra h
    have keep (k : ℕ) (hk : n ≤ k) : d k i = d n i := by
      induction k, hk using Nat.le_induction with
      | base => rfl
      | succ k hk ih =>
        obtain ⟨r, hr⟩ := (hd k).2
        have hi : i ≠ a k := fun e => h ⟨k, hk, e.symm⟩
        rw [hr, update, ite_eq_left ⟨hl k hk, hi⟩, ih]
    apply noLow (d n i)
    intro k
    obtain ⟨j, hj, he⟩ := he (max n k)
    exact ⟨j, by omega, ((hd j).1.2 i he).trans_eq (keep j (by omega))⟩
  cases m
  · intro i n he
    exact serve i n he fun k => ⟨max n k, le_max_right _ _, he _ (le_max_left _ _)⟩
  · intro i he n
    obtain ⟨t, ht, hit⟩ := he n
    obtain ⟨k, hk, e⟩ := serve i t (fun j hj =>
      Finset.mem_biUnion.2 ⟨t, Finset.mem_range.2 (by omega), hit⟩) he
    exact ⟨k, ht.trans hk, e⟩

/-- In the enabled-only algorithm, `z + n` never decreases for a
waiting thread and is constant on continuously enabled suffixes. -/
theorem ageing_weak {z : ℕ → ι → ℤ} (hs : Ageing P E a z) : Weak (fun n i => i ∈ E n) a := by
  intro i n he
  by_contra h
  have keep (k : ℕ) (hk : n ≤ k) : z k i + k = z n i + n := by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have hi : i ≠ a k := fun e => h ⟨k, hk, e.symm⟩
      have hm := he k hk
      have hmem := (hs.2 k).1 hm
      have hx := (hs.2 k).2.2.2 i ((hs.2 (k+1)).1 (he _ (by omega)))
      rw [ite_eq_right (not_or.mpr ⟨not_not_intro hmem, hi⟩), ite_eq_left hm] at hx
      omega
  refine no_bounded_picks (P := P) (fun k j => z k j + k)
    (fun k => (hs.2 k).1 (hs.2 k).2.1) ?_ (z n i + n) ?_
  · intro k j hj hz
    have hx := (hs.2 k).2.2.2 j hj
    split at hx
    · omega
    · rename_i hr
      have ht := not_or.mp hr
      refine ⟨not_not.mp ht.1, ht.2, ?_⟩
      split at hx <;> omega
  · intro t
    let k := max n t
    have hk := keep k (le_max_left _ _)
    have hm := (hs.2 k).2.2.1 i (he k (le_max_left _ _))
    exact ⟨k, le_max_right _ _, by omega⟩

end SSA.FairPools.Proofs
