module

public import Silmaril.SSA.RetainedNames.Projection

/-! # The two private supports and the shared heap -/

public section

namespace Silmaril.SSA.RetainedNames.Proofs

open _root_.SSA Nom SepAlg Machine
open scoped Pointwise

universe u

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W ι : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {El : ι → Type u} [∀ i, Nominal 𝔸 (El i)]

variable {M : Machine 𝔸 S W} {L : Context 𝔸 El W} {X Y : Type u}
  [Nominal 𝔸 X] [Nominal 𝔸 Y] {P₁ P₂ : Set W} {Q₁ : Set (X × W)} {Q₂ : Set (Y × W)}
  {c₁ c₁' : Tree (knownSig 𝔸 S El W).R X} {c₂ c₂' : Tree (knownSig 𝔸 S El W).R Y}
  {K I D B : Finset 𝔸} {h : W}

/-- I bounds all the names this thread has seen. K records possible sharing.
Postconditions are transported only along runs fresh for K. -/
private structure Track (M : Machine 𝔸 S W) (L : Context 𝔸 El W) (Q : Set (X × W))
    (c : Tree (knownSig 𝔸 S El W).R X) (h : W) (K I : Finset 𝔸) : Prop where
  acts : Acts (Allowed M L) c
  tree : Supports (↑I : Set 𝔸) c
  heap : supp h ⊆ I
  known : K ⊆ I
  safe : ¬ (M.withKnown El).Faults c (h, Kn.some K)
  post : ∀ A x z, (M.withKnown El).Exits c (h, Kn.some K) A x z → Disjoint A K → (x, z.1) ∈ Q

private theorem Track.start (ha : Acts (Allowed M L) c₁) (hc : Supports (↑D : Set 𝔸) c₁)
    (hh : supp h ⊆ D) (hQ : Supports (↑D : Set 𝔸) Q₁)
    (ht : (M.withKnown El).Triple c₁ (kn P₁) (knPost Q₁)) (hm : h ∈ P₁) :
    Track M L Q₁ c₁ h D D := by
  have hin : (h, Kn.some D) ∈ kn P₁ := ⟨hm, D, rfl⟩
  refine ⟨ha, hc, hh, Finset.Subset.refl _, (ht _ hin _ _ (join_emp _)).1, ?_⟩
  intro A x z ex hd
  obtain ⟨q, hj, hq⟩ := ht.exits (supports_knPost hQ) hin (join_emp _) ex
    (by rw [NomSepAlg.supp_emp, Finset.empty_union]; exact hd)
  rw [join_func hj (join_emp q)]
  exact hq.1

private theorem Track.next (ht : Track M L Q₁ c₁ h K I) (hi : (M.withKnown El).NoInvent)
    {A K' : Finset 𝔸} {h' : W}
    (st : (M.withKnown El).Step c₁ (h, Kn.some K) A c₁' (h', Kn.some K'))
    (hk : K ⊆ K') (hA : A ⊆ K' ∪ B) : Track M L Q₁ c₁' h' K' (I ∪ (K' ∪ B)) := by
  obtain ⟨htree, hheap⟩ := st.supports hi ht.tree
  rw [supp_knownState] at htree
  rw [supp_knownState, supp_knownState] at hheap
  have bound : I ∪ (supp h ∪ K) ∪ A ⊆ I ∪ (K' ∪ B) :=
    Finset.union_subset_union (Finset.union_subset (Finset.Subset.refl _)
      (Finset.union_subset ht.heap ht.known)) hA
  refine ⟨?_, supports_mono bound htree, Finset.subset_union_left.trans (hheap.trans bound),
    Finset.subset_union_left.trans Finset.subset_union_right, ?_, ?_⟩
  · obtain ⟨a, κ, _, b, rfl, _, _, _, _, _, rfl⟩ := st
    exact ht.acts.node.2 b
  · rintro ⟨d, z, a, κ, hr, e, hn⟩
    exact ht.safe ⟨d, z, a, κ, .step st hr, e, hn⟩
  · intro C x z ex hd
    have hdA : Disjoint A K := by
      obtain ⟨_, _, _, _, _, _, _, _, _, hd', _⟩ := st
      rw [supp_knownState] at hd'
      exact hd'.mono_right Finset.subset_union_right
    exact ht.post _ _ _ (.step st ex) (Finset.disjoint_union_left.2 ⟨hdA, hd.mono_right hk⟩)

variable [DecidableEq ι] {u₀ : W} {w w' : W × Free ι}

/-- The private part of either support avoids the entire opposite support and
the entire shared heap (including surplus from releases to already-free locks). -/
private def Running (M : Machine 𝔸 S W) (L : Context 𝔸 El W)
    (Q₁ : Set (X × W)) (Q₂ : Set (Y × W)) (u₀ : W) (D : Finset 𝔸)
    (c₁ : Tree (knownSig 𝔸 S El W).R X) (c₂ : Tree (knownSig 𝔸 S El W).R Y)
    (w : W × Free ι) : Prop :=
  ∃ h₁ h₂ p s q F K₁ I₁ K₂ I₂, w.2 = Free.some F ∧ (s, Free.some F) ∈ LockInv (locks M L) ∧
    Join h₁ h₂ p ∧ Join p s q ∧ Join q u₀ w.1 ∧
    Track M L Q₁ c₁ h₁ K₁ I₁ ∧ Track M L Q₂ c₂ h₂ K₂ I₂ ∧
    I₁ ⊆ D ∧ I₂ ⊆ D ∧ supp s ⊆ D ∧
    Disjoint (I₁ \ K₁) (I₂ ∪ supp s) ∧ Disjoint (I₂ \ K₂) (I₁ ∪ supp s)

private theorem Running.swap (ht : Running M L Q₁ Q₂ u₀ D c₁ c₂ w) :
    Running M L Q₂ Q₁ u₀ D c₂ c₁ w := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, he, hi, hj, hs, hu, t₁, t₂, d₁, d₂, ds, p₁, p₂⟩ := ht
  exact ⟨_, _, _, _, _, _, _, _, _, _, he, hi, join_comm hj, hs, hu, t₂, t₁, d₂, d₁, ds, p₂, p₁⟩

-- Fresh private names come only from B. A newly shared name is in K',
-- which in turn can only draw on the acting thread and the old shared heap.
omit [Infinite 𝔸] in
private theorem separate {K' J H R R' : Finset 𝔸}
    (left : Disjoint (I \ K) (J ∪ R)) (right : Disjoint (J \ H) (I ∪ R))
    (hk : K ⊆ K') (hb : K' ⊆ I ∪ R) (hr : R' ⊆ R ∪ K') (hd : Disjoint B (J ∪ R)) :
    Disjoint ((I ∪ (K' ∪ B)) \ K') (J ∪ R') ∧ Disjoint (J \ H) ((I ∪ (K' ∪ B)) ∪ R') := by
  simp only [Finset.disjoint_left, Finset.subset_iff, Finset.mem_sdiff, Finset.mem_union] at *
  grind only

private theorem Running.left (ht : Running M L Q₁ Q₂ u₀ D c₁ c₂ w)
    (hW : NomSepAlg.W1 𝔸 W) (hi : (M.withKnown El).NoInvent)
    (st : (shared M L).Step c₁ w B c₁' w') (hd : Disjoint B D) :
    Running M L Q₁ Q₂ u₀ (D ∪ B) c₁' c₂ w' := by
  obtain ⟨h₁, h₂, p, s, q, F, K₁, I₁, K₂, I₂, he, inv, hj, hs, hu, t₁, t₂, d₁, d₂, ds, p₁, p₂⟩ := ht
  have eq : w = (w.1, Free.some F) := Prod.ext rfl he
  rw [eq] at st
  obtain ⟨hs₁, hj₁, hj₂⟩ := join_assoc (join_comm hj) hs
  obtain ⟨fr, hg, hw⟩ := join_assoc (join_comm hj₂) hu
  obtain ⟨h', s', hs', F', K', A, he', inv', hj', hw', loc, hk, hK, hA, hS⟩ :=
    project_step hW t₁.acts t₁.safe t₁.tree t₁.heap t₁.known
      (p₁.mono_right Finset.subset_union_right) inv hj₁ hw st (hd.mono_right d₁)
  obtain ⟨q', hq', hu'⟩ := join_assoc' hw' hg
  obtain ⟨p', hp', hs'⟩ := join_assoc' (join_comm hq') hj'
  have dK := hK.trans (Finset.union_subset d₁ ds)
  exact ⟨h', h₂, p', s', q', F', K', _, K₂, I₂, he', inv', join_comm hp', hs', hu',
    t₁.next hi loc hk hA, t₂,
    Finset.union_subset (d₁.trans Finset.subset_union_left)
      (Finset.union_subset_union dK (Finset.Subset.refl _)),
    d₂.trans Finset.subset_union_left,
    (hS.trans (Finset.union_subset ds dK)).trans Finset.subset_union_left,
    separate p₁ p₂ hk hK hS (hd.mono_right (Finset.union_subset d₂ ds))⟩

private theorem Running.reaches (ht : Running M L Q₁ Q₂ u₀ D c₁ c₂ w)
    (hW : NomSepAlg.W1 𝔸 W) (hi : (M.withKnown El).NoInvent)
    (hr : (shared M L).PReaches D c₁ c₂ w c₁' c₂' w') :
    ∃ D', Running M L Q₁ Q₂ u₀ D' c₁' c₂' w' := by
  induction hr with
  | refl => exact ⟨_, ht⟩
  | step st hd _ ih =>
    cases st with
    | left st => exact ih (ht.left hW hi st hd)
    | right st => exact ih (ht.swap.left hW hi st hd).swap

private theorem Running.node (ht : Running M L Q₁ Q₂ u₀ D c₁ c₂ w) :
    ∀ a κ, c₁ = Tree.node a κ → (shared M L).step a w ≠ none := by
  obtain ⟨_, _, _, _, _, F, _, _, _, _, he, _, hj, hs, hu, t, _⟩ := ht
  obtain ⟨_, _, hj'⟩ := join_assoc hj hs
  obtain ⟨_, _, hj''⟩ := join_assoc hj' hu
  rw [show w = (w.1, Free.some F) from Prod.ext rfl he]
  exact node_safe t.acts t.safe hj''

variable {q g : W × Free ι}

theorem pool_reaches (hW : NomSepAlg.W1 𝔸 W) (hi : M.NoInvent)
    (a₁ : Acts (Allowed M L) c₁) (a₂ : Acts (Allowed M L) c₂)
    (t₁ : (M.withKnown El).Triple c₁ (kn P₁) (knPost Q₁))
    (t₂ : (M.withKnown El).Triple c₂ (kn P₂) (knPost Q₂))
    (known : Known D c₁ c₂ w) (hQ₁ : Supports (↑D : Set 𝔸) Q₁) (hQ₂ : Supports (↑D : Set 𝔸) Q₂)
    (init : q ∈ star (up ι (star P₁ P₂)) (LockInv (locks M L))) (frame : Join q g w)
    (run : (shared M L).PReaches D c₁ c₂ w c₁' c₂' w') :
    (∀ a κ, c₁' = Tree.node a κ → (shared M L).step a w' ≠ none) ∧
    (∀ a κ, c₂' = Tree.node a κ → (shared M L).step a w' ≠ none) ∧
    ∃ h₁ h₂ p s q', Join h₁ h₂ p ∧ s ∈ LockInv (locks M L) ∧
      Join (p, Free.none) s q' ∧ Join q' g w' ∧
      (∀ x, c₁' = Tree.ret x → (x, h₁) ∈ Q₁) ∧ (∀ y, c₂' = Tree.ret y → (y, h₂) ∈ Q₂) := by
  obtain ⟨⟨p, pf⟩, ⟨s, sf⟩, ⟨⟨h₁, h₂, h₁P, h₂P, hj⟩, ep⟩, inv, hs⟩ := init
  obtain ⟨F, ρ, γ, es, hρ, hγ⟩ := inv
  dsimp only at ep es
  subst pf sf
  obtain ⟨hs0, eq⟩ := lock_join_none.1 hs
  rw [show q = (q.1, Free.some F) from Prod.ext rfl eq] at frame
  obtain ⟨hu, eg, ew⟩ := lock_join_some.1 frame
  have bound := known.sw
  rw [show w = (w.1, Free.some F) from Prod.ext rfl ew, supp_lockState, hW _ _ _ hu,
    hW _ _ _ hs0, hW _ _ _ hj] at bound
  simp only [Finset.union_subset_iff] at bound
  have ht : Running M L Q₁ Q₂ g.1 D c₁ c₂ w :=
    ⟨h₁, h₂, p, s, q.1, F, D, D, D, D, ew, ⟨F, ρ, γ, rfl, hρ, hγ⟩, hj, hs0, hu,
      Track.start a₁ known.s₁ bound.1.1.1 hQ₁ t₁ h₁P,
      Track.start a₂ known.s₂ bound.1.1.2 hQ₂ t₂ h₂P,
      Finset.Subset.refl _, Finset.Subset.refl _, bound.1.2, by simp, by simp⟩
  obtain ⟨_, ht'⟩ := ht.reaches hW (withKnown_noInvent hi hW) run
  refine ⟨ht'.node, ht'.swap.node, ?_⟩
  obtain ⟨h₁', h₂', p', s', q', F', _, _, _, _, ef, inv', hp', hs', hu', tr₁, tr₂, _⟩ := ht'
  refine ⟨h₁', h₂', p', (s', Free.some F'), (q', Free.some F'), hp', inv',
    lock_join_none.2 ⟨hs', rfl⟩, lock_join_some.2 ⟨hu', eg, ef⟩, ?_, ?_⟩
  · rintro x rfl
    exact tr₁.post _ _ _ (.ret _ _) (Finset.disjoint_empty_left _)
  · rintro y rfl
    exact tr₂.post _ _ _ (.ret _ _) (Finset.disjoint_empty_left _)

private theorem reaches_ret {x : X} {y : Y} (run : (shared M L).PExits D c₁ c₂ w B x y w') :
    (shared M L).PReaches D c₁ c₂ w (Tree.ret x) (Tree.ret y) w' := by
  induction run with
  | ret => exact .refl _ _ _ _
  | step hs hd _ ih => exact .step hs hd ih

theorem pool_exits (hW : NomSepAlg.W1 𝔸 W) (hi : M.NoInvent)
    (a₁ : Acts (Allowed M L) c₁) (a₂ : Acts (Allowed M L) c₂)
    (t₁ : (M.withKnown El).Triple c₁ (kn P₁) (knPost Q₁))
    (t₂ : (M.withKnown El).Triple c₂ (kn P₂) (knPost Q₂))
    (known : Known D c₁ c₂ w) (hQ₁ : Supports (↑D : Set 𝔸) Q₁) (hQ₂ : Supports (↑D : Set 𝔸) Q₂)
    (init : q ∈ star (up ι (star P₁ P₂)) (LockInv (locks M L))) (frame : Join q g w)
    {x : X} {y : Y} (run : (shared M L).PExits D c₁ c₂ w B x y w') :
    ∃ q', Join q' g w' ∧ ((x, y), q') ∈
      starPost (upPost ι (parPost 𝔸 Q₁ Q₂)) (LockInv (locks M L)) := by
  obtain ⟨_, _, h₁, h₂, p, s, q', hp, hs, hj, hu, hx, hy⟩ :=
    pool_reaches hW hi a₁ a₂ t₁ t₂ known hQ₁ hQ₂ init frame (reaches_ret run)
  exact ⟨q', hu, (p, Free.none), s, ⟨⟨h₁, h₂, hp, hx x rfl, hy y rfl⟩, rfl⟩, hs, hj⟩

end Silmaril.SSA.RetainedNames.Proofs
