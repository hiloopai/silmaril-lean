module

public import Silmaril.SSA.AssertionSigma.Representation.Defs

/-! # Observable covers, may-transformers and partial maps -/

public section

namespace Silmaril.SSA.AssertionSigma.Proofs

variable {X Y : Type*} {B : Tests Y} {F : Set Y → Set X} {r : X → Set Y}

/-- The largest representing relation is unique up to observational closure. -/
theorem kernel_eq_hull (h : Represents B F r) (x : X) : kernel B F x = hull B (r x) := by
  ext y
  exact ⟨fun k Q q a => (show x ∈ may r Q from h Q q ▸ k Q q a),
    fun k Q q a => (h Q q).symm ▸ (show x ∈ may r Q from k Q q a)⟩

theorem represents_kernel (h : PreservesCovers B F) : Represents B F (kernel B F) := by
  intro Q q
  ext x
  constructor
  · intro a
    by_contra n
    let S := {U | U ∈ B ∧ x ∉ F U}
    have cover : Q ⊆ ⋃₀ S := by
      intro y b
      by_contra nc
      exact n ⟨y, fun U u m => Classical.byContradiction fun no => nc ⟨U, ⟨u, no⟩, m⟩, b⟩
    obtain ⟨_, ⟨U, ⟨_, no⟩, rfl⟩, yes⟩ := h Q q S (fun _ u => u.1) cover a
    exact no yes
  · rintro ⟨y, k, b⟩
    exact k Q q b

/-- Representation for an arbitrary family of tests, even without all joins. -/
theorem covers_iff_represents : PreservesCovers B F ↔ ∃ r, Represents B F r := by
  refine ⟨fun h => ⟨_, represents_kernel h⟩, ?_⟩
  rintro ⟨r, h⟩ Q q S s cover x a
  rw [h Q q] at a
  obtain ⟨y, hy, b⟩ := a
  obtain ⟨U, u, m⟩ := cover b
  exact ⟨F U, ⟨U, u, rfl⟩, (h U (s u)).symm ▸ (show x ∈ may r U from ⟨y, hy, m⟩)⟩

/-- In a topology or a powerset the cover condition is exactly join preservation. -/
theorem unions_iff_covers (hu : ∀ S ⊆ B, ⋃₀ S ∈ B) :
    PreservesUnions B F ↔ PreservesCovers B F := by
  constructor
  · intro h Q q S s cover x a
    have incl : insert Q S ⊆ B := Set.insert_subset q s
    have e := h _ incl
    rw [Set.sUnion_insert, Set.union_eq_right.mpr cover, h S s] at e
    rw [e]
    exact ⟨F Q, ⟨Q, Set.mem_insert _ _, rfl⟩, a⟩
  · intro h S s
    refine Set.Subset.antisymm (h _ (hu S s) S s fun _ a => a) ?_
    rintro x ⟨_, ⟨U, u, rfl⟩, a⟩
    have e := h U (s u) {⋃₀ S} (Set.singleton_subset_iff.mpr (hu S s))
      (by simpa using Set.subset_sUnion_of_mem u) a
    simpa using e

/-- On sets the representing relation is literally unique. -/
theorem powerset_representation :
    PreservesUnions Set.univ F ↔ ∃! r, Represents Set.univ F r := by
  rw [unions_iff_covers (fun _ _ => Set.mem_univ _), covers_iff_represents]
  refine ⟨fun ⟨r, h⟩ => ⟨r, h, ?_⟩, fun ⟨r, h, _⟩ => ⟨r, h⟩⟩
  intro s g
  funext x
  simpa only [hull_eq_of_singletons (B := Set.univ) (fun _ => Set.mem_univ _)] using
    (kernel_eq_hull g x).symm.trans (kernel_eq_hull h x)

theorem graph_inter (f : X → Option Y) : PreservesInter B (may (graph f)) := by
  intro U _ W _
  ext x
  constructor
  · rintro ⟨y, h, u, w⟩
    exact ⟨⟨y, h, u⟩, y, h, w⟩
  · rintro ⟨⟨y, h, u⟩, z, g, w⟩
    exact ⟨y, h, u, Option.some.inj (g.symm.trans h) ▸ w⟩

section Topology

variable [TopologicalSpace Y]

theorem hull_opens (K : Set Y) : hull (opens Y) K = closure K := by
  ext y
  simp only [hull, opens, Set.mem_ofPred_eq, mem_closure_iff, Set.inter_comm]

private theorem unions_open : ∀ S ⊆ opens Y, ⋃₀ S ∈ opens Y :=
  fun _ h => isOpen_sUnion fun _ u => h u

/-- Over topological opens the canonical outcome sets are closed. -/
theorem closed_representation (h : PreservesUnions (opens Y) F) :
    Represents (opens Y) F (kernel (opens Y) F) ∧ ∀ x, IsClosed (kernel (opens Y) F x) := by
  have e := represents_kernel ((unions_iff_covers unions_open).mp h)
  exact ⟨e, fun x => by rw [kernel_eq_hull e x, hull_opens]; exact isClosed_closure⟩

/-- Binary meets correspond to preirreducibility, allowing empty outcome sets. -/
theorem inter_iff_preirreducible (e : Represents (opens Y) F r) :
    PreservesInter (opens Y) F ↔ ∀ x, IsPreirreducible (r x) := by
  constructor
  · intro h x U W u w a b
    have m := h U u W w
    rw [e _ (u.inter w), e U u, e W w] at m
    exact (show x ∈ may r (U ∩ W) from m.symm ▸ (show x ∈ may r U ∩ may r W from ⟨a, b⟩))
  · intro h U u W w
    rw [e _ (IsOpen.inter u w), e U u, e W w]
    ext x
    exact ⟨fun ⟨y, a, b, c⟩ => ⟨⟨y, a, b⟩, y, a, c⟩, fun ⟨a, b⟩ => h x U W u w a b⟩

private theorem graph_hull (f : X → Option Y) (x : X) :
    hull (opens Y) (graph f x) = (f x).elim ∅ (fun y => closure {y}) := by
  rw [hull_opens]
  cases e : f x with
  | none => simp [graph, e]
  | some y => simp [graph, e]

theorem partial_unique [T0Space Y] {f g : X → Option Y}
    (e : Represents (opens Y) F (graph f)) (e' : Represents (opens Y) F (graph g)) :
    f = g := by
  funext x
  have h := (kernel_eq_hull e x).symm.trans (kernel_eq_hull e' x)
  rw [graph_hull, graph_hull] at h
  cases hf : f x <;> cases hg : g x <;> simp only [hf, hg, Option.elim] at h
  · rfl
  · exact False.elim (Set.nonempty_iff_ne_empty.mp (Set.singleton_nonempty _).closure h.symm)
  · exact False.elim (Set.nonempty_iff_ne_empty.mp (Set.singleton_nonempty _).closure h)
  · exact congrArg some (IsGenericPoint.eq h isGenericPoint_closure)

/-- Existence needs quasi-sobriety. T₀ gives uniqueness separately. -/
theorem partial_representation [QuasiSober Y] :
    PreservesUnions (opens Y) F ∧ PreservesInter (opens Y) F ↔
      ∃ f : X → Option Y, Represents (opens Y) F (graph f) := by
  constructor
  · rintro ⟨j, m⟩
    obtain ⟨e, cl⟩ := closed_representation j
    have irr := (inter_iff_preirreducible e).mp m
    have ex (x : X) : ∃ a : Option Y, kernel (opens Y) F x = a.elim ∅ (fun y => closure {y}) := by
      rcases (kernel (opens Y) F x).eq_empty_or_nonempty with h | h
      · exact ⟨none, h⟩
      · obtain ⟨y, hy⟩ := QuasiSober.sober ⟨h, irr x⟩ (cl x)
        exact ⟨some y, hy.symm⟩
    choose f hf using ex
    have a : Agrees (opens Y) Set.univ (kernel (opens Y) F) (graph f) := by
      apply agrees_iff_hull.mpr
      intro x _
      rw [← kernel_eq_hull e x, graph_hull, hf]
    exact ⟨f, fun U u => (e U u).trans (by simpa using a U u)⟩
  · rintro ⟨f, e⟩
    refine ⟨(unions_iff_covers unions_open).mpr (covers_iff_represents.mpr ⟨_, e⟩), ?_⟩
    intro U u W w
    rw [e _ (IsOpen.inter u w), e U u, e W w]
    exact graph_inter f U u W w

/-- Even one input suffices to force the extra spatial hypothesis of §4.2. -/
theorem quasiSober_iff_representation :
    QuasiSober Y ↔ ∀ F : Set Y → Set Unit, PreservesUnions (opens Y) F →
      PreservesInter (opens Y) F → ∃ f : Unit → Option Y, Represents (opens Y) F (graph f) := by
  constructor
  · intro h F j m
    let _ := h
    exact partial_representation.mp ⟨j, m⟩
  · intro h
    constructor
    intro K i c
    let r : Unit → Set Y := fun _ => K
    have e : Represents (opens Y) (may r) r := fun _ _ => rfl
    obtain ⟨f, g⟩ := h (may r) ((unions_iff_covers unions_open).mpr
      (covers_iff_represents.mpr ⟨_, e⟩)) ((inter_iff_preirreducible e).mpr fun _ => i.2)
    have a := (kernel_eq_hull g ()).symm.trans (kernel_eq_hull e ())
    rw [graph_hull, hull_opens, c.closure_eq] at a
    cases t : f () with
    | none => rw [t] at a; exact (i.1.ne_empty a.symm).elim
    | some y => rw [t] at a; exact ⟨y, a⟩

/-- Taking the discrete topology recovers exactly §4.2 on sets. -/
theorem powerset_partial_representation {Z : Type*} {G : Set Z → Set X} :
    PreservesUnions Set.univ G ∧ PreservesInter Set.univ G ↔
      ∃! f : X → Option Z, Represents Set.univ G (graph f) := by
  let _ : TopologicalSpace Z := ⊥
  have : DiscreteTopology Z := ⟨rfl⟩
  have e : opens Z = Set.univ := Set.eq_univ_of_forall fun Q => isOpen_discrete Q
  rw [← e, partial_representation]
  exact ⟨fun ⟨f, h⟩ => ⟨f, h, fun _ g => partial_unique g h⟩, fun ⟨f, h, _⟩ => ⟨f, h⟩⟩

/-- The domain is open and the partial function is continuous there:
the inverse image of every open is already open in X. -/
theorem open_partial_representation [TopologicalSpace X] [QuasiSober Y] [T0Space Y]
    (h : ∀ U, IsOpen U → IsOpen (F U)) (j : PreservesUnions (opens Y) F)
    (m : PreservesInter (opens Y) F) :
    ∃! f : X → Option Y, Represents (opens Y) F (graph f) ∧
      Observable (opens X) (opens Y) (graph f) := by
  obtain ⟨f, e⟩ := partial_representation.mp ⟨j, m⟩
  exact ⟨f, ⟨e, fun U u => (e U u) ▸ h U u⟩, fun _ a => partial_unique a.1 e⟩

end Topology

/-! The demonic reading on unrestricted sets. -/

private theorem finite_basis (top : F Set.univ = Set.univ)
    (meet : PreservesInter Set.univ F) (d : PreservesDirected F) (x : X) :
    ∃ K : Set Y, K.Finite ∧ ∀ Q, x ∈ F Q ↔ K ⊆ Q := by
  classical
  let S := {K : Set Y | K.Finite}
  have all : ⋃₀ S = Set.univ := Set.eq_univ_of_forall fun y => ⟨{y}, Set.finite_singleton _, rfl⟩
  have dir : DirectedOn (· ⊆ ·) S :=
    fun U u W w => ⟨U ∪ W, Set.Finite.union u w, Set.subset_union_left, Set.subset_union_right⟩
  have hx : x ∈ ⋃₀ (F '' S) := by rw [← d S ⟨∅, Set.finite_empty⟩ dir, all, top]; trivial
  obtain ⟨_, ⟨U, fin, rfl⟩, accept⟩ := hx
  have ex : ∃ n, ∃ K : Set Y, K.Finite ∧ K.ncard = n ∧ x ∈ F K :=
    ⟨_, U, fin, rfl, accept⟩
  obtain ⟨K, fk, n, k⟩ := Nat.find_spec ex
  refine ⟨K, fk, fun Q => ?_⟩
  have law := meet K trivial Q trivial
  constructor
  · intro q
    have t : x ∈ F (K ∩ Q) := law.symm ▸ (show x ∈ F K ∩ F Q from ⟨k, q⟩)
    have min : K.ncard ≤ (K ∩ Q).ncard :=
      n.le.trans (Nat.find_min' ex ⟨K ∩ Q, fk.inter_of_left _, rfl, t⟩)
    rw [← Set.eq_of_subset_of_ncard_le Set.inter_subset_left min fk]
    exact Set.inter_subset_right
  · intro q
    rw [Set.inter_eq_left.mpr q] at law
    exact (law ▸ k).2

/-- On powersets, preserving finite meets (including top) and directed
joins characterizes demonic liberal choice among finitely many outcomes. -/
theorem demonic_finite :
    F Set.univ = Set.univ ∧ PreservesInter Set.univ F ∧ PreservesDirected F ↔
      ∃ r : X → Set Y, (∀ x, (r x).Finite) ∧ F = liberal r := by
  constructor
  · rintro ⟨t, m, d⟩
    choose r fin spec using finite_basis t m d
    exact ⟨r, fin, funext fun Q => Set.ext fun x => spec x Q⟩
  · rintro ⟨r, fin, rfl⟩
    refine ⟨Set.eq_univ_of_forall fun _ => Set.subset_univ _, ?_, ?_⟩
    · intro U _ W _
      ext x
      exact Set.subset_inter_iff
    · intro S s d
      ext x
      constructor
      · intro h
        obtain ⟨U, u, a⟩ := d.exists_mem_subset_of_finite_of_subset_sUnion s (fin x) h
        exact ⟨_, ⟨U, u, rfl⟩, a⟩
      · rintro ⟨_, ⟨U, u, rfl⟩, a⟩
        exact Set.Subset.trans a (Set.subset_sUnion_of_mem u)

end Silmaril.SSA.AssertionSigma.Proofs
