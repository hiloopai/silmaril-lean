module

public import Silmaril.Formats.Sqlite.BTree.Physical.Defs

/-! Proofs about the structural properties of physical B-trees:
uniform height uniqueness. -/
@[expose] public section
namespace Silmaril.Proofs.Formats.Sqlite.BTree.Physical.Structure

open Silmaril.Formats.Sqlite.BTree.Physical

/-- Height uniqueness for table tree uniform depth, by induction on the
uniform proof itself. We generalize over `h₂` so it stays universally
quantified through the induction. -/
theorem tableUniform_unique {h₁ : Nat} {tree : TableTree}
    (u₁ : tree.Uniform h₁) : ∀ {h₂}, tree.Uniform h₂ → h₁ = h₂ := by
  induction u₁ with
  | leaf => intro h₂ u₂; cases u₂; rfl
  | @node height page children hlen₁ huni₁ ih =>
    intro h₂ u₂
    cases u₂ with
    | @node height₂ _ _ hlen₂ huni₂ =>
      congr 1
      have hpos : 0 < children.length := by
        rw [hlen₁]; simp [TableInteriorPage.children]
      obtain ⟨child, hmem⟩ := List.exists_mem_of_length_pos hpos
      exact ih child hmem (huni₂ child hmem)

theorem indexUniform_unique {h₁ : Nat} {tree : IndexTree}
    (u₁ : tree.Uniform h₁) : ∀ {h₂}, tree.Uniform h₂ → h₁ = h₂ := by
  induction u₁ with
  | leaf => intro h₂ u₂; cases u₂; rfl
  | @node height page children hlen₁ huni₁ ih =>
    intro h₂ u₂
    cases u₂ with
    | @node height₂ _ _ hlen₂ huni₂ =>
      congr 1
      have hpos : 0 < children.length := by
        rw [hlen₁]; simp [IndexInteriorPage.children]
      obtain ⟨child, hmem⟩ := List.exists_mem_of_length_pos hpos
      exact ih child hmem (huni₂ child hmem)

end Silmaril.Proofs.Formats.Sqlite.BTree.Physical.Structure
