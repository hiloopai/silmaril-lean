module

public import Silmaril.Machine.BehSet.Defs
public import Mathlib.Order.SetNotation

/-! # Behaviour sets: lattice and law-closure theorems

PROVED (standard axioms only):

**Complete lattice** (inherited from `Set`):
* `BehSet Event` with `⊆` is a `CompleteLattice` via `Set.instCompleteLattice`.

**Refinement direction** (see `Defs` for the convention):
* `refines_iff_le` — refinement (`⊆`) agrees with the lattice `≤`.
* `bot_refines` — the empty behaviour set refines every behaviour set.
* `refines_top` — every behaviour set refines the universal behaviour set.

**Law-restricted subclasses — prefix closure:**

| Operation | Preserves `PrefixClosed`? | Proof |
|-----------|--------------------------|-------|
| `⊓` (intersection) | ✓ | `PrefixClosed.inf` |
| `⊔` (union) | ✓ | `PrefixClosed.sup` |
| `⊥` (empty set) | ✓ | `PrefixClosed.bot` |
| `⊤` (full set) | ✓ | `PrefixClosed.top` |
| `⨅` (indexed inf) | ✓ | `PrefixClosed.iInf` |
| `⨆` (indexed sup) | ✓ | `PrefixClosed.iSup` |

Prefix-closed sets form a complete sublattice of `BehSet Event`.

**Law-restricted subclasses — extension closure:**

| Operation | Preserves `ExtensionClosed`? |
|-----------|------------------------------|
| `⊔` (union) | ✓ `ExtensionClosed.sup` |
| `⊓` (intersection) | ✗ (not proved; counterexample exists) |

Extension closure is preserved by joins but not meets.

**Connection point.** The SC/TSO refinement `scBehSet ≤ tsoBehSet` (see
`Machine.MemoryModel.ScTso`) is an instance of `Refines`.
-/

@[expose] public section

namespace Silmaril.Machine.BehSet

universe v

variable {Event : Type v}

/-! ## Refinement and lattice order -/

/-- Refinement agrees with the lattice `≤`. -/
theorem refines_iff_le (A B : BehSet Event) : Refines A B ↔ A ≤ B := Iff.rfl

/-- Refinement is antisymmetric: mutual refinement is equality. -/
theorem refines_antisymm {A B : BehSet Event} (hAB : Refines A B) (hBA : Refines B A) :
    A = B := le_antisymm hAB hBA

/-- The empty behaviour set refines every behaviour set. -/
theorem bot_refines (P : BehSet Event) : Refines ⊥ P := Set.empty_subset P

/-- Every behaviour set refines the universal behaviour set. -/
theorem refines_top (P : BehSet Event) : Refines P ⊤ := Set.subset_univ P

/-! ## Prefix-closed subclass is a complete sublattice -/

/-- The empty set is trivially prefix-closed. -/
theorem PrefixClosed.bot : PrefixClosed (⊥ : BehSet Event) :=
  fun _ _ h => h.elim

/-- The full set is trivially prefix-closed. -/
theorem PrefixClosed.top : PrefixClosed (⊤ : BehSet Event) :=
  fun _ _ _ => Set.mem_univ _

/-- Intersection preserves prefix closure. -/
theorem PrefixClosed.inf {A B : BehSet Event}
    (hA : PrefixClosed A) (hB : PrefixClosed B) : PrefixClosed (A ⊓ B) :=
  fun ts ts' h => ⟨hA ts ts' h.1, hB ts ts' h.2⟩

/-- Union preserves prefix closure. -/
theorem PrefixClosed.sup {A B : BehSet Event}
    (hA : PrefixClosed A) (hB : PrefixClosed B) : PrefixClosed (A ⊔ B) := by
  intro ts ts' h
  rcases h with hA' | hB'
  · exact Or.inl (hA ts ts' hA')
  · exact Or.inr (hB ts ts' hB')

/-- Indexed intersection preserves prefix closure. -/
theorem PrefixClosed.iInf {ι : Type*} {f : ι → BehSet Event}
    (h : ∀ i, PrefixClosed (f i)) : PrefixClosed (⨅ i, f i) := by
  intro ts ts' hmem i
  exact h i ts ts' (hmem i)

/-- Indexed union preserves prefix closure. -/
theorem PrefixClosed.iSup {ι : Type*} {f : ι → BehSet Event}
    (h : ∀ i, PrefixClosed (f i)) : PrefixClosed (⨆ i, f i) := by
  intro ts ts' ⟨i, hmem⟩
  exact ⟨i, h i ts ts' hmem⟩

/-! ## Extension-closed subclass -/

/-- Union preserves extension closure. -/
theorem ExtensionClosed.sup {A B : BehSet Event}
    (hA : ExtensionClosed A) (hB : ExtensionClosed B) : ExtensionClosed (A ⊔ B) := by
  intro ts hmem
  rcases hmem with hA' | hB'
  · obtain ⟨ts', hts', hne⟩ := hA ts hA'
    exact ⟨ts', Or.inl hts', hne⟩
  · obtain ⟨ts', hts', hne⟩ := hB ts hB'
    exact ⟨ts', Or.inr hts', hne⟩

end Silmaril.Machine.BehSet
