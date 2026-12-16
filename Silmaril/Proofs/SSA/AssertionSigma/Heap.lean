module

public import Silmaril.SSA.AssertionSigma.Heap.Defs

/-! # Comparing observable exits and heap tests with the powerset model -/

public section

namespace Silmaril.SSA.AssertionSigma.Proofs

open Silmaril.Relational.UB SSA.SepAlg

universe u

variable {H X E : Type u}

/-- Forbid the error exit. Universal safety then factors through catastrophic collapse. -/
theorem tagged_wp (r : Explicit X E) (Q : Set X) :
    tagged r ⊆ exits Q ∅ ↔ Catastrophic.wp (· ∈ Q) r.collapse := by
  by_cases h : r.Safe
  · rw [Explicit.collapse_of_safe h, Catastrophic.wp_defined]
    refine ⟨fun t y a => t (a := Sum.inl y) a, ?_⟩
    rintro t (y|e) a
    · exact t y a
    · exact (show e ∈ (∅ : Set E) from h ▸ (show e ∈ r.reasons from a))
  · rw [Explicit.collapse_of_unsafe h]
    refine ⟨fun t => h ?_, fun t => t.elim⟩
    exact Set.eq_empty_of_subset_empty fun e a => t (a := Sum.inr e) a

theorem liberal_reified (c : AssertionPowerset.Beh H X) (Q : Set (X × H)) :
    liberal (reified c) (exits Q ∅) = {h | Catastrophic.wp (· ∈ Q) (c h)} := by
  ext h
  change tagged _ ⊆ exits Q ∅ ↔ _
  rw [tagged_wp, (Catastrophic.collapse_reify_eq_iff _).mpr (.inr ⟨PUnit.unit⟩)]
  rfl

variable [SSA.SepAlg H] {P Q U : Set H}

/-- The same frame and the exclusion of faults are essential to this comparison. -/
theorem framed_wp (c : AssertionPowerset.Beh H X) (Q : AssertionPowerset.Post H X) :
    AssertionPowerset.wp c Q = {h | ∀ g w, Join h g w →
      w ∈ liberal (reified c) (exits {p | ∃ h', h' ∈ Q p.1 ∧ Join h' g p.2} ∅)} := by
  simp only [liberal_reified]
  rfl

/-- Every framed powerset equation implies agreement on any smaller vocabulary. -/
theorem powerset_agrees {c d : AssertionPowerset.Beh H X} (h : AssertionPowerset.Agree P c d)
    (B : Tests ((X × H) ⊕ PUnit)) :
    Agrees B (star P Set.univ) (reified c) (reified d) := by
  apply agrees_iff_hull.mpr
  intro w hw
  unfold reified
  rw [(AssertionPowerset.agree_iff _ _ _).mp h w hw]

theorem heapOpen_sUnion {S : Set (Set H)} (h : S ⊆ heapOpen H) : ⋃₀ S ∈ heapOpen H :=
  fun _ _ _ j ⟨P, p, a⟩ => ⟨P, p, h p j a⟩

theorem heapOpen_sInter {S : Set (Set H)} (h : S ⊆ heapOpen H) : ⋂₀ S ∈ heapOpen H :=
  fun _ _ _ j a _ q => h q j (a _ q)

theorem heapOpen_imp (P Q : Set H) : heapImp P Q ∈ heapOpen H := by
  intro _ _ _ j a _ _ k b
  obtain ⟨_, _, e⟩ := join_assoc j k
  exact a _ _ e b

theorem heap_imp_adj (h : U ∈ heapOpen H) : U ⊆ heapImp P Q ↔ U ∩ P ⊆ Q :=
  ⟨fun g x a => g a.1 _ _ (join_emp x) a.2, fun g _ a _ _ j b => g ⟨h j a, b⟩⟩

theorem heapOpen_star (P : Set H) (q : Q ∈ heapOpen H) : star P Q ∈ heapOpen H := by
  rintro h f w j ⟨a, b, p, k, e⟩
  obtain ⟨z, bz, az⟩ := join_assoc e j
  exact ⟨a, z, p, q bz k, az⟩

theorem heapOpen_wand (P : Set H) (q : Q ∈ heapOpen H) :
    AssertionPowerset.wand P Q ∈ heapOpen H := by
  intro h f w j a g p v k
  obtain ⟨u, hu, fu⟩ := join_assoc (join_comm j) k
  exact q (join_comm fu) (a g p u hu)

theorem heapOpen_emp : star ({emp} : Set H) Set.univ = Set.univ :=
  Set.eq_univ_of_forall fun h => ⟨emp, h, rfl, trivial, join_comm (join_emp h)⟩

theorem closed_contains_emp (h : Pᶜ ∈ heapOpen H) (p : P.Nonempty) : emp ∈ P :=
  Classical.byContradiction fun a => let ⟨w, b⟩ := p; h (join_comm (join_emp w)) a b

variable {L V : Type}

open AssertionPowerset (Heap)

theorem pointsTo_open (l : L) (v : V) :
    {h : Heap L V | h.get l = some v} ∈ heapOpen (Heap L V) := by
  intro h f w j a
  change h.get l = some v at a
  rcases j l with ⟨e, _⟩ | ⟨_, e⟩
  · simp [e] at a
  · exact e.trans a

/-- A closed precondition sufficient for an initial read must be empty. -/
theorem no_closed_read {P : Set (Heap L V)} (l : L) (h : Pᶜ ∈ heapOpen (Heap L V))
    (safe : ∀ w ∈ P, Heap.read l w ≠ ⊤) : P = ∅ := by
  by_contra ne
  exact safe _ (closed_contains_emp h (Set.nonempty_iff_ne_empty.mpr ne)) rfl

/-- The initial leak can allocate a fresh cell. Monotonicity of the suffix
on the observed postconditions is the locality assumption actually used. -/
theorem leak_refinement [DecidableEq L] [Infinite L] (v : V) {B : Tests X} {r : Heap L V → Set X}
    (hr : Observable (heapOpen (Heap L V)) B r) : Refines B Set.univ r (seq (leak v) r) := by
  intro Q q h a
  obtain ⟨i, e⟩ := Heap.fresh h
  have j := Heap.union_put (join_comm (join_emp h)) e (some v)
  rw [may_seq]
  exact ⟨_, ⟨(i, _), ⟨e, rfl⟩, rfl⟩, hr Q q (join_comm j) a.2⟩

/-- An observable extra cell witnesses strictness, even if its name never escapes. -/
theorem leak_strict [DecidableEq L] (i : L) (v : V) :
    ¬ Refines (heapOpen (Heap L V)) Set.univ (leak v) (fun h => {h}) := by
  intro a
  have x : Heap.empty ∈ may (leak v) {h : Heap L V | h.get i = some v} :=
    ⟨Heap.cell i v, ⟨(i, _), ⟨rfl, rfl⟩, rfl⟩, Heap.get_put _ i _⟩
  obtain ⟨_, rfl, q⟩ := a _ (pointsTo_open i v) ⟨trivial, x⟩
  cases q

/-- With no error tag, both divergence and an error-only behaviour have
empty results. An explicit error continuation distinguishes the two. -/
theorem error_detectable (e : E) :
    (Explicit.undefined (Result := X) e).results = ∅ ∧
    Sum.inr e ∈ tagged (Explicit.undefined (Result := X) e) ∧
    Sum.inr e ∉ tagged (Explicit.defined (Reason := E) (∅ : Set X)) :=
  ⟨rfl, rfl, id⟩

end Silmaril.SSA.AssertionSigma.Proofs
