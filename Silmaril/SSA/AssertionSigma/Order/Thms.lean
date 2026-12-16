module

public import Silmaril.SSA.AssertionSigma.Defs

/-! # Polarity and equations for arbitrary families of observable tests -/

public section

namespace Silmaril.SSA.AssertionSigma

variable {X Y Z : Type*} {A : Tests X} {B : Tests Y} {C : Tests Z}
variable {P : Set X} {r s t : X → Set Y}

/-- Complementation exchanges existential and universal tests even with nondeterminism. -/
theorem liberal_dual (r : X → Set Y) (Q : Set Y) : liberal r Q = (may r Qᶜ)ᶜ := by
  ext x
  simp [liberal, may, Set.Nonempty, Set.subset_def]

theorem may_top (r : X → Set Y) : may r Set.univ = {x | (r x).Nonempty} := by
  simp [may]

theorem may_bot (r : X → Set Y) : may r ∅ = ∅ := by simp [may]

theorem liberal_bot (r : X → Set Y) : liberal r ∅ = {x | r x = ∅} := by
  simp [liberal]

theorem may_seq (r : X → Set Y) (s : Y → Set Z) (Q : Set Z) :
    may (seq r s) Q = may r (may s Q) := by
  ext x
  exact ⟨fun ⟨z, ⟨y, hy, hz⟩, hQ⟩ => ⟨y, hy, z, hz, hQ⟩,
    fun ⟨y, hy, z, hz, hQ⟩ => ⟨z, ⟨y, hy, hz⟩, hQ⟩⟩

theorem Observable.seq {k : Y → Set Z} (h : Observable A B r) (g : Observable B C k) :
    Observable A C (seq r k) :=
  fun Q hQ => by rw [may_seq]; exact h _ (g Q hQ)

theorem may_guard (P : Set X) (r : X → Set Y) (Q : Set Y) :
    may (guard P r) Q = P ∩ may r Q := by
  ext x
  exact ⟨fun ⟨y, ⟨p, hy⟩, q⟩ => ⟨p, y, hy, q⟩, fun ⟨p, y, hy, q⟩ => ⟨y, ⟨p, hy⟩, q⟩⟩

theorem refines_iff_hull : Refines B P r s ↔ ∀ x ∈ P, r x ⊆ hull B (s x) :=
  ⟨fun h _x p y hy Q q a => h Q q ⟨p, y, hy, a⟩,
   fun h Q q x ⟨p, _y, hy, a⟩ => h x p hy Q q a⟩

theorem subset_hull (B : Tests Y) (K : Set Y) : K ⊆ hull B K :=
  fun y hy _ _ q => ⟨y, hy, q⟩

theorem hull_le {K L : Set Y} (h : K ⊆ hull B L) : hull B K ⊆ hull B L :=
  fun _ k Q q a => let ⟨_y, hy, b⟩ := k Q q a; h hy Q q b

theorem Refines.refl (r : X → Set Y) : Refines B P r r := fun _ _ _ h => h.2

theorem Refines.trans (h : Refines B P r s) (g : Refines B P s t) : Refines B P r t :=
  fun Q q _ a => g Q q ⟨a.1, h Q q a⟩

theorem agrees_iff : Agrees B P r s ↔ Refines B P r s ∧ Refines B P s r :=
  ⟨fun h => ⟨fun Q q _ a => (h Q q ▸ a).2, fun Q q _ a => ((h Q q).symm ▸ a).2⟩,
   fun ⟨h, g⟩ Q q => Set.Subset.antisymm (fun _ a => ⟨a.1, h Q q a⟩) (fun _ a => ⟨a.1, g Q q a⟩)⟩

/-- A canonical complete invariant for observational equality. -/
theorem agrees_iff_hull : Agrees B P r s ↔ ∀ x ∈ P, hull B (r x) = hull B (s x) := by
  rw [agrees_iff, refines_iff_hull, refines_iff_hull]
  exact ⟨fun ⟨f, g⟩ x hx => Set.Subset.antisymm (hull_le (f x hx)) (hull_le (g x hx)),
    fun h => ⟨fun x p => h x p ▸ subset_hull B (r x), fun x p => (h x p).symm ▸ subset_hull B (s x)⟩⟩

theorem agrees_iff_guard : Agrees B P r s ↔ Agrees B Set.univ (guard P r) (guard P s) := by
  simp only [Agrees, may_guard, Set.univ_inter]

theorem refines_iff_guard : Refines B P r s ↔ Refines B Set.univ (guard P r) (guard P s) := by
  simp only [Refines, may_guard, Set.univ_inter]
  exact ⟨fun h Q q _ a => ⟨a.1, h Q q a⟩, fun h Q q _ a => (h Q q a).2⟩

theorem refines_iff_closed : Refines B P r s ↔ ∀ Q ∈ B, P ∩ liberal s Qᶜ ⊆ liberal r Qᶜ := by
  simp only [liberal_dual, compl_compl]
  exact ⟨fun h Q q _ a b => a.2 (h Q q ⟨a.1, b⟩),
    fun h Q q _ a => Classical.byContradiction fun b => h Q q ⟨a.1, b⟩ a.2⟩

/-- The continuation must send permitted tests to permitted tests. -/
theorem Refines.suffix {k : Y → Set Z} (h : Refines B P r s) (g : Observable B C k) :
    Refines C P (seq r k) (seq s k) := by
  intro Q q
  rw [may_seq, may_seq]
  exact h _ (g Q q)

theorem Refines.prefix {k : Z → Set X} {U : Set Z} (h : Refines B P r s)
    (g : U ⊆ liberal k P) : Refines B U (seq k r) (seq k s) := by
  intro Q q
  rw [may_seq, may_seq]
  exact fun _ ⟨u, x, hx, hr⟩ => ⟨x, hx, h Q q ⟨g u hx, hr⟩⟩

theorem diverge_le (r : X → Set Y) : Refines B P (fun _ => ∅) r :=
  refines_iff_hull.mpr fun _ _ => Set.empty_subset _

theorem prefix_le (k : X → Set X) (hk : ∀ x ∈ P, k x ⊆ {x}) : Refines B P (seq k r) r :=
  refines_iff_hull.mpr fun x p _y ⟨_z, hz, hy⟩ => subset_hull _ _ ((hk x p hz) ▸ hy)

theorem hull_eq_of_singletons (h : ∀ y, {y} ∈ B) (K : Set Y) : hull B K = K :=
  Set.Subset.antisymm (fun y hy => let ⟨_, hz, e⟩ := hy {y} (h y) rfl; e ▸ hz) (subset_hull _ _)

theorem agrees_iff_eq_of_singletons (h : ∀ y, {y} ∈ B) :
    Agrees B P r s ↔ ∀ x ∈ P, r x = s x := by
  simp only [agrees_iff_hull, hull_eq_of_singletons h]

/-- On deterministic partial behaviours, may success is exactly termination
with liberal correctness. This equivalence is false for arbitrary relations. -/
theorem may_graph (f : X → Option Y) (Q : Set Y) :
    may (graph f) Q = may (graph f) Set.univ ∩ liberal (graph f) Q := by
  ext x
  cases e : f x <;> simp [may, liberal, graph, e, Set.Nonempty, Set.subset_def]

/-- A closed postcondition has a closed liberal precondition. -/
theorem Observable.closed (h : Observable A B r) {Q : Set Y} (q : Qᶜ ∈ B) :
    (liberal r Q)ᶜ ∈ A := by
  rw [liberal_dual, compl_compl]; exact h _ q

/-- No finite exit is distinguishable from divergence iff there are no
such exits, provided that the always-true test is allowed. -/
theorem agrees_diverge (top : Set.univ ∈ B) :
    Agrees B P r (fun _ => ∅) ↔ ∀ x ∈ P, r x = ∅ := by
  rw [agrees_iff, refines_iff_hull]
  exact ⟨fun h x p => Set.eq_empty_of_subset_empty fun _ a => (h.1 x p a _ top trivial).choose_spec.1,
    fun h => ⟨fun x p => by rw [h x p]; exact Set.empty_subset _, diverge_le r⟩⟩

end Silmaril.SSA.AssertionSigma
