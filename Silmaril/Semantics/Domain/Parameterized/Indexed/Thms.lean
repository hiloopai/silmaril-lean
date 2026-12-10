module

public import Silmaril.Semantics.Domain.Parameterized.Indexed.Defs
public import Silmaril.Semantics.Domain.Parameterized.Continuous.Thms
public import Silmaril.Semantics.Domain.Examples

/-! # Pointwise refinement and representation of recursive predicates -/

public section

namespace Silmaril.Semantics.Domain.Parameterized

open Accept

variable {I P Q : Type*} {A : I → Type*}

section Lattice

variable [Preorder P] [Preorder Q]

theorem indexed_le_iff {f g : P →o IndexedLang A} :
    f ≤ g ↔ ∀ p i, f p i ⊆ g p i := Iff.rfl

theorem mem_indexed_iSup {J : Sort*} (f : J → P →o IndexedLang A) (p : P) (i : I) (a : A i) :
    a ∈ (⨆ j, f j) p i ↔ ∃ j, a ∈ f j p i := by
  simp [OrderHom.iSup_apply, iSup_apply]

theorem mem_indexed_iInf {J : Sort*} (f : J → P →o IndexedLang A) (p : P) (i : I) (a : A i) :
    a ∈ (⨅ j, f j) p i ↔ ∀ j, a ∈ f j p i := by
  simp [OrderHom.iInf_apply, iInf_apply]

/-- Predicate quantification form of induction. The quantifier ranges over
all indexed predicates, so instantiating it at the least relation is valid. -/
theorem mem_lfp_iff_forall_closed (F : P × IndexedLang A →o IndexedLang A)
    (p : P) (i : I) (a : A i) :
    a ∈ lfp F p i ↔ ∀ M : IndexedLang A, (∀ j, F (p, M) j ⊆ M j) → a ∈ M i :=
  ⟨fun ha _ hM => lfp_le F hM i ha, fun h => h (lfp F p) (lfp_unfold F p).le⟩

/-- To lower mutually recursive predicates to one predicate on tagged facts,
check one unfolding against the independently supplied target body. -/
theorem lfp_eraseSigma (F : P × IndexedLang A →o IndexedLang A)
    (G : Q × Set (Σ i, A i) →o Set (Σ i, A i)) (k : P →o Q)
    (comm : ∀ p x, eraseSigma (F (p, x)) = G (k p, eraseSigma x)) (p : P) :
    eraseSigma (lfp F p) = lfp G (k p) :=
  DFunLike.congr_fun (lfp_fusion (k := k) (F := F) (G := G)
    (h := (indexedLangIso (A := A)).toOrderEmbedding.toOrderHom)
    indexedLangIso.to_galoisConnection (DFunLike.ext _ _ fun x => comm x.1 x.2)) p

end Lattice

section Partial

@[simp] theorem mem_results (f : ∀ i, Part (A i)) (i : I) (a : A i) :
    a ∈ results f i ↔ a ∈ f i := Iff.rfl

theorem results_le_iff {f g : ∀ i, Part (A i)} : results f ≤ results g ↔ f ≤ g := Iff.rfl

theorem results_strict : Strict (results (A := A)) :=
  funext fun _ => Set.ext fun a => iff_false_intro (Part.notMem_none a)

/-- With a common result type these are the fibers of the usual partial-function graph. -/
theorem results_eq_outcomes {B : Type*} (f : I → Part B) :
    results f = outcomes (graph f) := rfl

/-- A local graph equation suffices for adequacy at every key. The relation
may be nondeterministic away from graphs of partial functions. -/
theorem results_fix [OmegaCompletePartialOrder P] [Preorder Q]
    (F : P × (∀ i, Part (A i)) →𝒄 (∀ i, Part (A i)))
    (G : Q × IndexedLang A →o IndexedLang A) (k : P →o Q)
    (comm : ∀ p x, results (F (p, x)) = G (k p, results x)) (p : P) :
    results (fix F p) = lfp G (k p) :=
  DFunLike.congr_fun (fix_lfp_fusion (k := k) (F := F) (G := G)
    (h := results.toMono) results.ωScottContinuous results_strict
    (DFunLike.ext _ _ fun x => comm x.1 x.2)) p

end Partial

end Silmaril.Semantics.Domain.Parameterized
