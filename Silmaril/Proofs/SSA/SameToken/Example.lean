module

public import Silmaril.SSA.SameToken.Zero.Thms
public import Silmaril.SSA.SameToken.Read.Thms
public import Silmaril.SSA.UniformTotal.Invariant.Thms
public import Silmaril.SSA.RunEffectStarts.Lock.Thms

/-! **Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/total-runs.md` §4 (O1)(c),
revision `95e9c8ce9ffb4a0ef2b90529e09df2e79f50fad2`.
Independent Silmaril proofs at a common obligation token. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Pool.SameToken.Example.Proofs

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg TotalBounds
open scoped Pointwise ProdAlg

noncomputable section

variable {ℓ a i j : ℕ} {D : Finset ℕ} {o : Obs} {O : Finset ℕ}

/-- Even points-to-any formulas determine the lock map, though they
need not determine the heap. -/
theorem fixedLocks (A : Type) [DecidableEq A] [Infinite A] : FixedLocks (thr A).sem := by
  intro φ
  change ∀ {p q}, p ∈ φ.body.sem → q ∈ φ.body.sem → p.2.2.1 = q.2.2.1
  induction φ.body with
  | emp | pt | lock | hdl =>
    intro p q hp hq
    exact congrArg (fun r : Part A (Heap A) (SSA.Std.Fml A) => r.2.2.1) (hp.trans hq.symm)
  | ptAny => rintro p q ⟨_, rfl⟩ ⟨_, rfl⟩; rfl
  | star _ _ h k =>
    rintro p q ⟨_, _, hp, hp', jp⟩ ⟨_, _, hq, hq', jq⟩
    have e := jp.2.2.1
    rw [h hp hq, k hp' hq'] at e
    exact join_func e jq.2.2.1

/-- The lock is unheld and admits a fitting start above any
reservation, for any return type of the standard calculus. -/
theorem entry (l : SSA.Std.sigD16.LTy) (ℓ a : ℕ) (o : Obs) (v : Val ℕ) (D : Finset ℕ) :
    NoHeld (input ℓ a o v).1 ∧ heldLevels T.lvl (input ℓ a o v).1 = ∅ ∧
      HasStart (model ℕ).sig ((model ℕ).lab l) T.sem D (input ℓ a o v).1 := by
  have free : NoHeld (input ℓ a o v).1 := noHeld_cell_iff.mpr rfl
  refine ⟨free, ?_, ?_⟩
  · apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨k, c, hc, held, _⟩
    cases (free k c hc).symm.trans held
  · exact RunEffects.Starts.hasStart_withLock (R := protects a v) (thr_precise _) rfl
      (join_comm (join_emp (Heap.single a v)))

private theorem exposed (ℓ a : ℕ) (o : Obs) (v : Val ℕ) :
    Exposed T.sem ℓ (protects a v) (input ℓ a o v).1 := by
  refine exposed_cell rfl ?_ (fun _ => rfl)
  intro bad
  cases bad with
  | direct mem h | nested mem h _ =>
    change _ = SSA.Std.statePart (Heap.single a v) at mem
    rw [mem] at h
    cases h

/-- A reservation supporting the holding covers both addresses. -/
theorem names (cover : supp (input ℓ a o (.num i)).1 ⊆ D) : ℓ ∈ D ∧ a ∈ D := by
  change supp (cell (Heap ℕ) ℓ (LCell.full false (protects a (.num i)))) ⊆ D at cover
  rw [supp_cell, Finset.insert_subset_iff] at cover
  refine ⟨cover.1, ?_⟩
  have sup := supports_iff_supp.mpr cover.2
  have hs : Supports (↑D : Set ℕ) a := by
    intro π hπ
    exact (SSA.Std.Body.pt.inj (congrArg SSA.Std.Fml.body (sup π hπ))).1
  simpa only [supp_name, Finset.singleton_subset_iff] using supports_iff_supp.mp hs

/-- Bare return uniformly bounds the probe on one input, for any token. -/
theorem singleton (ℓ a i : ℕ) (o : Obs) (s : Finset ℕ) :
    Uniform (post ℓ a o) s (probe ℓ a) {input ℓ a o (.num i)} := by
  refine ⟨Tree.ret (.num i), fun q mem D _ cover => ?_⟩
  obtain rfl : q = input ℓ a o (.num i) := mem
  obtain ⟨hl, ha⟩ := names cover
  exact bound_return (probe_eq hl ha).1 rfl

/-- There is no common upper tree even when the reservation is fixed first. -/
theorem no_common (different : i ≠ j) (hl : ℓ ∈ D) (ha : a ∈ D) (allowed : o.Allows 0 O)
    (b : T.Tr ((model ℕ).lab K)) :
    ¬ (Bounds (post ℓ a o) D (probe ℓ a) b (input ℓ a o (.num i)) ∧
       Bounds (post ℓ a o) D (probe ℓ a) b (input ℓ a o (.num j))) := by
  rintro ⟨left, right⟩
  have ne : protects a (.num i) ≠ protects a (.num j) :=
    fun eq => different (Val.num.inj (SSA.Std.Body.pt.inj (congrArg SSA.Std.Fml.body eq)).2)
  have changeTag : retag ℓ (protects a (.num j)) (input ℓ a o (.num i)).1 = (input ℓ a o (.num j)).1 :=
    retag_cell ℓ _ _
  have tot := right.2 0 O allowed
  unfold SafePT at tot
  rw [← changeTag] at tot
  have paired := zero_meet (fixedLocks ℕ) thr_noHeld ne hl (exposed ℓ a o (.num i))
    (left.2 0 O allowed) tot
  have fit := (entry K ℓ a o (.num i) D).2.2
  obtain ⟨L, _, both⟩ := return_mem Heap.w1 fit (probe_eq hl ha).1 left.1 paired
  obtain ⟨_, mem, _⟩ := both _ (FMap.val_single_self ..)
  have same := congrArg Prod.fst (Set.mem_singleton_iff.mp mem)
  change retag ℓ (protects a (.num j)) (input ℓ a o (.num i)).1 = (input ℓ a o (.num i)).1 at same
  rw [changeTag] at same
  have atKey := congrArg (fun r : Part ℕ (Heap ℕ) T.Fml => r.2.2.1.val ℓ) same
  change (FMap.single ℓ (LCell.full false (protects a (.num j)))).val ℓ =
    (FMap.single ℓ (LCell.full false (protects a (.num i)))).val ℓ at atKey
  simp only [FMap.val_single_self, Option.some.injEq] at atKey
  exact ne (congrArg LCell.fml atKey.symm)

/-- Amalgamation fails with identical tokens, including the explicit
ceiling-zero token with exact empty lockset and the absent token. -/
theorem counterexample (different : i ≠ j) (allowed : o.Allows 0 O) (ℓ a : ℕ) (s : Finset ℕ) :
    let P := {input ℓ a o (.num i)} ∪ {input ℓ a o (.num j)}
    Uniform (post ℓ a o) s (probe ℓ a) {input ℓ a o (.num i)} ∧
    Uniform (post ℓ a o) s (probe ℓ a) {input ℓ a o (.num j)} ∧
    Pointwise (post ℓ a o) s (probe ℓ a) P ∧ ¬ Uniform (post ℓ a o) s (probe ℓ a) P := by
  have left := singleton ℓ a i o s
  have right := singleton ℓ a j o s
  refine ⟨left, right, ?_, ?_⟩
  · rintro q (h | h)
    · exact left.imp fun _ hb => hb q h
    · exact right.imp fun _ hb => hb q h
  · rintro ⟨b, hb⟩
    let D := s ∪ (supp (input ℓ a o (.num i)).1 ∪ supp (input ℓ a o (.num j)).1)
    have hi : supp (input ℓ a o (.num i)).1 ⊆ D := Finset.subset_union_left.trans Finset.subset_union_right
    have hj : supp (input ℓ a o (.num j)).1 ⊆ D := Finset.subset_union_right.trans Finset.subset_union_right
    exact no_common different (names hi).1 (names hi).2 allowed b
      ⟨hb _ (.inl rfl) D Finset.subset_union_left hi, hb _ (.inr rfl) D Finset.subset_union_left hj⟩

/-- Exact boundary for the two numerical contents with explicit
tokens and no held levels. In particular the initial top ceiling
permits the probe itself as a common witness. -/
theorem uniform_iff (different : i ≠ j) (m : WithTop ℕ) (ℓ a : ℕ) (s : Finset ℕ) :
    Uniform (post ℓ a (.obs m ∅)) s (probe ℓ a)
      ({input ℓ a (.obs m ∅) (.num i)} ∪ {input ℓ a (.obs m ∅) (.num j)}) ↔ 0 < m := by
  constructor
  · intro h
    by_contra low
    obtain rfl : m = 0 := le_antisymm (le_of_not_gt low) bot_le
    exact (counterexample different (Obs.allows_self 0 ∅) ℓ a s).2.2.2 h
  · intro pos
    have self (n : ℕ) (D : Finset ℕ) (h : supp (input ℓ a (.obs m ∅) (.num n)).1 ⊆ D) :
        Bounds (post ℓ a (.obs m ∅)) D (probe ℓ a) (probe ℓ a) (input ℓ a (.obs m ∅) (.num n)) := by
      obtain ⟨hl, ha⟩ := names h
      refine ⟨LeR.refl (probe_eq hl ha).1.valid, fun m' O allowed => ?_⟩
      obtain ⟨rfl, rfl⟩ := Obs.allows_obs.mp allowed
      exact probe_total pos hl ha
    refine ⟨probe ℓ a, fun q h D _ cover => ?_⟩
    rcases h with (rfl : q = input ℓ a (.obs m ∅) (.num i)) | (rfl : q = input ℓ a (.obs m ∅) (.num j))
    · exact self i D cover
    · exact self j D cover

end
end SSA.Pool.SameToken.Example.Proofs
