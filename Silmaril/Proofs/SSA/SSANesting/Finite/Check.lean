module

public import Silmaril.SSA.SSANesting.Finite.Defs

/-! Correctness and termination bound of the finite nesting test. -/

public section

namespace SSA.Ord.Flow.Proofs

variable {B X Y : Type} [Fintype B] [DecidableEq B]

/-- Each nonfinal round adds at least one node. Apply the leastness principle
of the inductive predicate to the resulting successor-closed set. -/
private theorem saturate_correct (seed : Finset (Option B)) (next : Option B → Finset (Option B))
    (P : Option B → Prop) (base : ∀ i ∈ seed, P i)
    (step : ∀ i, P i → ∀ j ∈ next i, P j)
    (least : ∀ s : Finset (Option B), seed ⊆ s → (∀ i ∈ s, next i ⊆ s) → ∀ i, P i → i ∈ s)
    (n : Option B) : n ∈ saturate next (Fintype.card (Option B)) seed ↔ P n := by
  suffices ∀ k (s : Finset (Option B)), Fintype.card (Option B) ≤ s.card + k →
      seed ⊆ s → (∀ i ∈ s, P i) → (n ∈ saturate next k s ↔ P n) from
    this _ seed (Nat.le_add_left _ _) (fun _ h => h) base
  intro k
  induction k with
  | zero =>
    intro s hk _ hs
    have eq : s = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hk
    exact ⟨hs n, fun _ => eq ▸ Finset.mem_univ n⟩
  | succ k ih =>
    intro s hk hseed hs
    let t := s ∪ s.biUnion next
    have st : s ⊆ t := Finset.subset_union_left
    change n ∈ (if t = s then s else saturate next k t) ↔ P n
    by_cases eq : t = s
    · rw [ite_eq_left eq]
      refine ⟨hs n, least s hseed ?_ n⟩
      intro i hi j hj
      have : j ∈ t := Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, hj⟩)
      exact eq ▸ this
    · rw [ite_eq_right eq]
      have lt : s.card < t.card :=
        Nat.lt_of_not_ge fun he => eq (Finset.eq_of_subset_of_card_le st he).symm
      refine ih t (by omega) (hseed.trans st) ?_
      intro j hj
      rcases Finset.mem_union.mp hj with hj | hj
      · exact hs j hj
      · obtain ⟨i, hi, hij⟩ := Finset.mem_biUnion.mp hj
        exact step i (hs i hi) j hij

variable {F : Flow B X Y}
  [∀ n x, Decidable (x ∈ F.use n)] [∀ n x, Decidable (x ∈ F.bound n)]
  [∀ n y, Decidable (y ∈ F.jump n)]

/-- Exact live-in computation for one variable, including at main. -/
theorem mem_liveBlocks (x : X) (n : Option B) : n ∈ F.liveBlocks x ↔ x ∈ F.live n := by
  unfold liveBlocks
  apply saturate_correct _ _ (F.Live x)
  · intro i hi
    exact .here (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2
  · rintro (_ | i) hi j hj
    · simp at hj
    · exact .back (Finset.mem_filter.mp hj).2.1 hi (Finset.mem_filter.mp hj).2.2
  · intro s hs hc i hi
    induction hi with
    | here hu hk => exact hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hk⟩)
    | back he _ hk ih => exact hc _ ih (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, hk⟩)

variable [Fintype X]

theorem mem_directBlocks (p n : Option B) : n ∈ F.directBlocks p ↔ F.DirectNest p n := by
  simp only [directBlocks, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and, mem_liveBlocks, DirectNest]

/-- The finite closure computes nonempty nesting, including self-nesting. -/
theorem mem_nestedBlocks (p n : Option B) : n ∈ F.nestedBlocks p ↔ F.Nests p n := by
  unfold nestedBlocks
  apply saturate_correct _ _ (F.Nests p)
  · exact fun i hi => .single ((mem_directBlocks p i).mp hi)
  · exact fun i hi j hj => .tail hi ((mem_directBlocks i j).mp hj)
  · intro s hs hc i hi
    induction hi with
    | single hd => exact hs ((mem_directBlocks _ _).mpr hd)
    | tail _ hd ih => exact hc _ ih ((mem_directBlocks _ _).mpr hd)

/-- With complete enumeration the search returns the unique canonical parent. -/
theorem findNestParent_eq (blocks : List B) (hall : ∀ b, b ∈ blocks)
    (b : B) (hr : F.Reach (some b)) (he : F.live none ⊆ F.inp) :
    F.findNestParent blocks b = some (F.nestingTree b) := by
  have hm : F.nestingTree b ∈ none :: blocks.map some := by
    cases F.nestingTree b with
    | none => exact List.mem_cons_self
    | some i => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, hall i, rfl⟩)
  have hp := nestingTree_parent hr
  cases h : F.findNestParent blocks b with
  | none =>
    have hn := List.find?_eq_none.mp h _ hm
    simp only [decide_eq_true_eq, mem_nestedBlocks] at hn
    exact (hn hp).elim
  | some p =>
    have hn := List.find?_some h
    simp only [decide_eq_true_eq, mem_nestedBlocks] at hn
    exact congrArg some (nestParent_unique he hr hn hp)

variable [Fintype Y] [DecidableEq Y]
  [∀ x, Decidable (x ∈ F.inp)] [∀ y, Decidable (y ∈ F.exit)]

/-- The check also rejects interfaces that assume their own definitions. -/
theorem checkNesting_iff : F.checkNesting = true ↔ F.UseFresh ∧ F.Nesting := by
  simp only [checkNesting, decide_eq_true_eq, mem_nestedBlocks, mem_liveBlocks]
  exact ⟨fun ⟨hf, hi, he, hv, hl⟩ => ⟨hf, hi, he, hv, hl⟩,
    fun ⟨hf, h⟩ => ⟨hf, h.irrefl, h.entry, h.consistent.var, h.consistent.label⟩⟩

/-- On reachable programs the test decides the existence of a dominance derivation. -/
theorem checkNesting_iff_derives (hr : ∀ b, F.Reach (some b)) :
    F.checkNesting = true ↔ ∃ D, F.Derives D := by
  exact checkNesting_iff.trans (derives_iff_nesting hr).symm

end SSA.Ord.Flow.Proofs
