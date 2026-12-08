module

public import Silmaril.Machine.BehSet.Defs
public import Mathlib.Order.SetNotation

/-! # Behaviour sets: lattice and law-closure theorems

PROVED (standard axioms only):

**Complete lattice** (inherited from `Set`):
* `BehSet Obs` with `⊆` is a `CompleteLattice` via `Set.instCompleteLattice`.

**Refinement direction** (see `Defs` for the convention):
* `refines_iff_le` — refinement (`⊆`) agrees with the lattice `≤`.
* `bot_refines` — the empty behaviour set refines every behaviour set.
* `refines_top` — every behaviour set refines the universal behaviour set.

**Embedding `FinBehSet` into `ObsBehSet`:**
* `FinBehSet.faithfulInObs` — `fin.toObsBehSet ⊆ obs` iff every finite trace
  in `fin` appears (tagged `ObsTrace.finite`) in `obs`. Order-reflecting: the
  embedding is faithful on the finite sub-lattice.

**Law-restricted subclasses — prefix closure (for `FinBehSet`):**

| Operation | Preserves `PrefixClosed`? | Proof |
|-----------|--------------------------|-------|
| `⊓` (intersection) | ✓ | `PrefixClosed.inf` |
| `⊔` (union) | ✓ | `PrefixClosed.sup` |
| `⊥` (empty set) | ✓ | `PrefixClosed.bot` |
| `⊤` (full set) | ✓ | `PrefixClosed.top` |
| `⨅` (indexed inf) | ✓ | `PrefixClosed.iInf` |
| `⨆` (indexed sup) | ✓ | `PrefixClosed.iSup` |

Prefix-closed sets form a complete sublattice of `FinBehSet Event`.

**Law-restricted subclasses — extension closure (for `FinBehSet`):**

| Operation | Preserves `ExtensionClosed`? |
|-----------|------------------------------|
| `⊔` (union) | ✓ `ExtensionClosed.sup` |
| `⊓` (intersection) | ✗ (not proved; counterexample exists) |

Extension closure is preserved by joins but not meets.

**Connection point.** The SC/TSO refinement `scBehSet ≤ tsoBehSet` (see
`Machine.MemoryModel.ScTso`) is an instance of `Refines` on `FinBehSet`.
-/

@[expose] public section

namespace Silmaril.Machine.BehSet

universe v

open Silmaril.Machine.ObsTrace

/-! ## Refinement and lattice order (generic `BehSet Obs`) -/

section GenericLattice

variable {Obs : Type v}

/-- Refinement agrees with the lattice `≤`. -/
theorem refines_iff_le (A B : BehSet Obs) : Refines A B ↔ A ≤ B := Iff.rfl

/-- Refinement is antisymmetric: mutual refinement is equality. -/
theorem refines_antisymm {A B : BehSet Obs} (hAB : Refines A B) (hBA : Refines B A) :
    A = B := le_antisymm hAB hBA

/-- The empty behaviour set refines every behaviour set. -/
theorem bot_refines (P : BehSet Obs) : Refines ⊥ P := Set.empty_subset P

/-- Every behaviour set refines the universal behaviour set. -/
theorem refines_top (P : BehSet Obs) : Refines P ⊤ := Set.subset_univ P

end GenericLattice

/-! ## Embedding `FinBehSet` into `ObsBehSet` -/

section FinToObs

variable {Event : Type v}

/-- **Faithfulness of the finite-to-obs embedding.**
`fin.toObsBehSet ⊆ obs` if and only if every finite trace in `fin` appears in
`obs` tagged as `ObsTrace.finite`. This shows the embedding `toObsBehSet` is
order-reflecting on the finite sub-lattice. -/
theorem faithfulInObs (fin : FinBehSet Event) (obs : ObsBehSet Event) :
    toObsBehSet fin ⊆ obs ↔ ∀ es ∈ fin, ObsTrace.finite es ∈ obs := by
  constructor
  · intro h es hes
    exact h ⟨es, hes, rfl⟩
  · intro h ot ⟨es, hes, hes_eq⟩
    rw [← hes_eq]
    exact h es hes

end FinToObs

/-! ## Prefix-closed subclass is a complete sublattice (for `FinBehSet`) -/

section PrefixClosedLattice

variable {Event : Type v}

/-- The empty set is trivially prefix-closed. -/
theorem PrefixClosed.bot : PrefixClosed (⊥ : FinBehSet Event) :=
  fun _ _ h => h.elim

/-- The full set is trivially prefix-closed. -/
theorem PrefixClosed.top : PrefixClosed (⊤ : FinBehSet Event) :=
  fun _ _ _ => Set.mem_univ _

/-- Intersection preserves prefix closure. -/
theorem PrefixClosed.inf {A B : FinBehSet Event}
    (hA : PrefixClosed A) (hB : PrefixClosed B) : PrefixClosed (A ⊓ B) :=
  fun ts ts' h => ⟨hA ts ts' h.1, hB ts ts' h.2⟩

/-- Union preserves prefix closure. -/
theorem PrefixClosed.sup {A B : FinBehSet Event}
    (hA : PrefixClosed A) (hB : PrefixClosed B) : PrefixClosed (A ⊔ B) := by
  intro ts ts' h
  rcases h with hA' | hB'
  · exact Or.inl (hA ts ts' hA')
  · exact Or.inr (hB ts ts' hB')

/-- Indexed intersection preserves prefix closure. -/
theorem PrefixClosed.iInf {ι : Type*} {f : ι → FinBehSet Event}
    (h : ∀ i, PrefixClosed (f i)) : PrefixClosed (⨅ i, f i) := by
  -- ⨅ i, f i = sInf (Set.range f).  Membership is definitionally
  -- ∀ r ∈ Set.range f, x ∈ r.  We state this explicitly so Lean can
  -- apply the ∀ as a function without having to unfold ⊆.
  intro ts ts' hmem s hs
  obtain ⟨i, rfl⟩ := Set.mem_range.mp hs
  have hmem' : ∀ r ∈ Set.range f, ts ++ ts' ∈ r := hmem
  exact h i ts ts' (hmem' (f i) (Set.mem_range.mpr ⟨i, rfl⟩))

/-- Indexed union preserves prefix closure. -/
theorem PrefixClosed.iSup {ι : Type*} {f : ι → FinBehSet Event}
    (h : ∀ i, PrefixClosed (f i)) : PrefixClosed (⨆ i, f i) := by
  -- ⨆ i, f i = sSup (Set.range f).  Membership is definitionally
  -- ∃ r ∈ Set.range f, x ∈ r.  We state this explicitly so Lean can
  -- destructure hmem without having to unfold ⊆.
  intro ts ts' hmem
  have hmem' : ∃ r ∈ Set.range f, ts ++ ts' ∈ r := hmem
  obtain ⟨r, hr, hts⟩ := hmem'
  obtain ⟨i, rfl⟩ := Set.mem_range.mp hr
  exact (show ∃ r ∈ Set.range f, ts ∈ r from
    ⟨f i, Set.mem_range.mpr ⟨i, rfl⟩, h i ts ts' hts⟩)

end PrefixClosedLattice

/-! ## Extension-closed subclass (for `FinBehSet`) -/

section ExtensionClosedLattice

variable {Event : Type v}

/-- Union preserves extension closure. -/
theorem ExtensionClosed.sup {A B : FinBehSet Event}
    (hA : ExtensionClosed A) (hB : ExtensionClosed B) : ExtensionClosed (A ⊔ B) := by
  intro ts hmem
  rcases hmem with hA' | hB'
  · obtain ⟨ts', hts', hne⟩ := hA ts hA'
    exact ⟨ts', Or.inl hts', hne⟩
  · obtain ⟨ts', hts', hne⟩ := hB ts hB'
    exact ⟨ts', Or.inr hts', hne⟩

end ExtensionClosedLattice

end Silmaril.Machine.BehSet
