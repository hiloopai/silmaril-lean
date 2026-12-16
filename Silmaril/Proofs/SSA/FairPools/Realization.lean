module

public import Silmaril.SSA.FairPools.Defs

/-!
# Realizing a fair sequence of choices by natural delays

New proof for Neel Krishnaswami's *ssa-v2*, fork plan §4.2.
Only the completeness argument looks ahead in the sequence to be realized.
-/

public section

namespace SSA.FairPools.Proofs

variable {ι : Type*} [DecidableEq ι] {m : Mode} {E : ℕ → Finset ι} {a : ℕ → ι}

/-- No reset from time n up to (but excluding) time k. -/
private def Wait (m : Mode) (E : ℕ → Finset ι) (a : ℕ → ι) (n : ℕ) (i : ι) (k : ℕ) : Prop :=
  n ≤ k ∧ ∀ t, n ≤ t → t < k → i ∈ tracked m E t ∧ i ≠ a t

private def Good (m : Mode) (E : ℕ → Finset ι) (a : ℕ → ι) (n : ℕ) (i : ι) (d : ℕ) : Prop :=
  ∀ k, Wait m E a n i k → i ∈ E k → k ≤ d ∧ (a k = i → d = k)

private theorem deadlines (hf : m.fair (fun n i => i ∈ E n) a) (n : ℕ) (i : ι) :
    ∃ r, Good m E a n i (n + r) := by
  by_cases hs : ∃ k, Wait m E a n i k ∧ a k = i
  · obtain ⟨k, hw, e⟩ := hs
    refine ⟨k - n, fun t ht _ => ?_⟩
    have hnk := hw.1
    have ht' : t ≤ k := le_of_not_gt fun h => (ht.2 k hw.1 h).2 e.symm
    refine ⟨by omega, fun e' => ?_⟩
    have hk' : k ≤ t := le_of_not_gt fun h => (hw.2 t ht.1 h).2 e'.symm
    omega
  have hn : ¬ Often (fun k => Wait m E a n i k ∧ i ∈ E k) := by
    intro h
    have hh (k : ℕ) (hk : n ≤ k) : i ∈ tracked m E k ∧ i ≠ a k := by
      obtain ⟨j, hj, hw, _⟩ := h (k+1)
      exact hw.2 k hk (by omega)
    obtain ⟨k, hk, e⟩ : ∃ k, n ≤ k ∧ a k = i := by
      cases m
      · exact hf i n fun k hk => (hh k hk).1
      · apply hf i _ n
        intro t
        obtain ⟨k, hk, _, he⟩ := h t
        exact ⟨k, hk, he⟩
    exact (hh k hk).2 e.symm
  obtain ⟨b, hb⟩ := not_forall.mp hn
  refine ⟨b, fun k hw he => ⟨?_, fun e => (hs ⟨k, hw, e⟩).elim⟩⟩
  have : k < b := lt_of_not_ge fun hk => hb ⟨k, hk, hw, he⟩
  omega

theorem fair_scheduled (ha : ∀ n, a n ∈ E n) (hf : m.fair (fun n i => i ∈ E n) a) :
    Scheduled m E a := by
  choose r hr using deadlines hf
  let d : ℕ → ι → ℕ := Nat.rec (fun i => 0 + r 0 i) fun n prev =>
    update (tracked m E n) n prev (a n) (r (n+1))
  have valid (n : ℕ) (i : ι) : Good m E a n i (d n i) := by
    induction n with
    | zero => exact hr 0 i
    | succ n ih =>
      change Good m E a (n+1) i (update _ _ _ _ _ _)
      unfold update
      split
      · rename_i hkeep
        intro k hw he
        apply ih k ⟨by have := hw.1; omega, ?_⟩ he
        intro j hj hjk
        rcases hj.eq_or_lt with rfl | hj
        · exact hkeep
        · exact hw.2 j hj hjk
      · exact hr _ _
  have now (n : ℕ) (i : ι) (hi : i ∈ E n) : n ≤ d n i ∧ (a n = i → d n i = n) :=
    valid n i n ⟨le_rfl, fun _ h h' => (not_lt_of_ge h h').elim⟩ hi
  refine ⟨d, fun n => ⟨⟨ha n, ?_⟩, r (n+1), rfl⟩⟩
  intro i hi
  rw [(now n (a n) (ha n)).2 rfl]
  exact (now n i hi).1

end SSA.FairPools.Proofs
