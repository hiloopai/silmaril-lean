module

public import Silmaril.SSA.SSANesting.Examples.Defs

/-! Interface-level counterexamples from Neel Krishnaswami's §3.6. -/

public section

namespace SSA.Ord.NestingExamples.Proofs

open Flow

section Computation

variable {k : Nat} {o : Option (Fin k) → List (Fin k)}
  {r : Option (Fin k) → List (Option (Fin k))}

local instance (n x) : Decidable (x ∈ (diagram o r).use n) :=
  inferInstanceAs (Decidable (x ∈ r n))

local instance (n x) : Decidable (x ∈ (diagram o r).bound n) :=
  inferInstanceAs (Decidable (x = n))

local instance (n y) : Decidable (y ∈ (diagram o r).jump n) :=
  inferInstanceAs (Decidable (y ∈ o n))

local instance (x) : Decidable (x ∈ (diagram o r).inp) := isFalse id

local instance (y) : Decidable (y ∈ (diagram o r).exit) := isFalse id

local instance (n i) : Decidable ((diagram o r).edge n i) :=
  inferInstanceAs (Decidable (i ∈ o n))

private theorem anc_total {B : Type} {D : B → Option B} {p q n : Option B}
    (hp : Anc D p n) (hq : Anc D q n) : Anc D p q ∨ Anc D q p := by
  induction hp with
  | refl => exact .inr hq
  | step ha ih =>
    rcases hq.eq_or_sanc with rfl | hq
    · exact .inl (.step ha)
    · exact ih hq

/-- (N2) fails for the full table when two incomparable blocks bind names used by a dead one. -/
theorem unreachable_fork :
    fork.UseFresh ∧ fork.Nesting ∧ ¬ fork.Reach (some 2) ∧ ¬ ∃ D, fork.Derives D := by
  obtain ⟨hf, hn⟩ := (checkNesting_iff (F := fork)).mp (by decide +kernel)
  have h0 : fork.Nests (some 0) (some 2) := (mem_nestedBlocks _ _).mp (by decide +kernel)
  have h1 : fork.Nests (some 1) (some 2) := (mem_nestedBlocks _ _).mp (by decide +kernel)
  refine ⟨hf, hn, ?_, ?_⟩
  · rintro ⟨l, hl⟩
    have noEdge : ∀ j, ¬ fork.edge j 2 := by decide +kernel
    cases hl with
    | snoc _ he => exact noEdge _ he
  · rintro ⟨D, hd⟩
    rcases anc_total (nests_sanc hd.isDer h0).anc (nests_sanc hd.isDer h1).anc with ha | ha
    · have path := (Path.nil (F := fork) none).snoc (i := 1) (by decide +kernel)
      simpa using hd.isDer.anc_mem_path path ha
    · have path := (Path.nil (F := fork) none).snoc (i := 0) (by decide +kernel)
      simpa using hd.isDer.anc_mem_path path ha

private theorem sdom_of_unique_pred {B X Y : Type} {F : Flow B X Y} {b : B}
    {p : Option B} (hne : p ≠ some b) (hu : ∀ j, F.edge j b → j = p) : F.SDom p (some b) := by
  refine ⟨?_, hne⟩
  intro l hl
  cases hl with
  | snoc prev he => exact List.mem_cons_of_mem _ (hu _ he ▸ prev.end_mem)

/-- (N4) The least and greatest derivations really can differ on the chain main → a → b. -/
theorem different_trees :
    chain.SDom (some 0) (some 1) ∧ ¬ chain.Nests (some 0) (some 1) ∧
      chain.Derives chain.nestingTree ∧ chain.nestingTree 1 = none ∧
      ∃ T, chain.Derives T ∧ (∀ b, chain.IsIdom (T b) b) ∧ T 1 = some 0 := by
  obtain ⟨hf, hn⟩ := (checkNesting_iff (F := chain)).mp (by decide +kernel)
  have hr : ∀ b, chain.Reach (some b) := by
    have ha : chain.Reach (some 0) := reach_main.edge (by decide +kernel)
    have both : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide
    intro b
    rcases both b with rfl | rfl
    · exact ha
    · exact ha.edge (by decide +kernel)
  have hs : chain.SDom (some 0) (some 1) := sdom_of_unique_pred (by decide) (by decide +kernel)
  have sep : ¬ chain.Nests (some 0) (some 1) := by
    rw [← mem_nestedBlocks]
    decide +kernel
  have flat := findNestParent_eq [0, 1] (by decide) 1 (hr 1) hn.entry
  have eq : chain.findNestParent [0, 1] 1 = some none := by decide +kernel
  obtain ⟨hd, _, T, ht, hm, _⟩ := canonical_derivations hf hn hr
  refine ⟨hs, sep, hd, Option.some.inj (flat.symm.trans eq), T, ht, hm, ?_⟩
  have opts : ∀ p : Option (Fin 2), p = none ∨ p = some 0 ∨ p = some 1 := by decide
  rcases opts (T 1) with h | h | h
  · have e := (hm 1).2 _ hs
    rw [h] at e
    cases e.eq_main
  · exact h
  · exact ((hm 1).1.2 h).elim

/-- (N4) The two ancestry inclusions alone do not enforce the jump premise. -/
theorem invalid_intermediate :
    longer.Nesting ∧ Rooted middle ∧
      (∀ p b, (p = none ∨ longer.Nests p (some b)) → SAnc middle p (some b)) ∧
      (∀ p b, SAnc middle p (some b) → longer.SDom p (some b)) ∧
      ¬ longer.Derives middle := by
  have hn := (checkNesting_iff (F := longer)).mp (by decide +kernel)
  have mid : ∀ b, middle b = none ∨ (b = 2 ∧ middle b = some 0) := by decide
  have root : Rooted middle := by
    intro b
    apply Anc.step
    rcases mid b with eq | ⟨_, eq⟩
    · rw [eq]
      exact .refl _
    · rw [eq]
      exact .step (.refl _)
  refine ⟨hn.2, root, ?_, ?_, ?_⟩
  · have all : ∀ p b, some b ∈ longer.nestedBlocks p → p = none := by decide +kernel
    intro p b hp
    have eq := hp.elim id (fun h => all _ _ ((mem_nestedBlocks _ _).mpr h))
    rw [eq]
    exact root.anc_main _
  · intro p b hp
    change Anc middle p (middle b) at hp
    rcases mid b with he | ⟨rfl, he⟩
    · rw [he] at hp
      rw [hp.eq_main]
      exact sdom_main b
    · rw [he] at hp
      rcases hp.eq_or_sanc with rfl | hs
      · have h01 : longer.SDom (some 0) (some 1) :=
          sdom_of_unique_pred (by decide) (by decide +kernel)
        have h12 : longer.SDom (some 1) (some 2) :=
          sdom_of_unique_pred (by decide) (by decide +kernel)
        exact ⟨h01.1.trans h12.1, by decide⟩
      · have eq : p = none := Anc.eq_main hs
        rw [eq]
        exact sdom_main _
  · intro hd
    have ha : Anc middle (some 0) (some 1) :=
      hd.isDer.edge (j := some 1) (i := 2) (by decide +kernel)
    have hs := ha.sanc_of_ne (by decide)
    cases Anc.eq_main hs

/-- (N3) Irreflexivity cannot be dropped for unreachable blocks. -/
theorem dead_cycle :
    cycle.UseFresh ∧ cycle.live none ⊆ cycle.inp ∧ cycle.Consistent ∧
      cycle.Nests (some 0) (some 0) ∧ ¬ cycle.Nesting := by
  have hc : cycle.Nests (some 0) (some 0) := (mem_nestedBlocks _ _).mp (by decide +kernel)
  refine ⟨?_, ?_, ?_, hc, fun h => h.irrefl _ hc⟩
  · unfold UseFresh
    decide +kernel
  · have he : ∀ x, none ∉ cycle.liveBlocks x := by decide +kernel
    exact fun x hx => (he x ((mem_liveBlocks _ _).mpr hx)).elim
  · exact ⟨fun _ x _ => .inr ⟨x, rfl⟩, fun _ y _ => .inr ⟨y, rfl⟩⟩

end Computation

end SSA.Ord.NestingExamples.Proofs
