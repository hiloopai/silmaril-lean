module

public import Silmaril.SSA.RestrictiveExits.Store
import Silmaril.Proofs.SSA.RestrictiveExits.Store

/-! Inlining under a store with a read-only grade obtained from a heap law. -/

public section
namespace Silmaril.SSA.RestrictiveExits.Cell

open _root_.SSA _root_.SSA.Ref _root_.SSA.Std
open scoped ProdAlg

theorem formula_cell : formula.assn = cell := fml_pt_assn loc zero 0

theorem formula_live (γ : (model ℕ).env ctx) : ∃ w, w ∈ formula.assn.sat γ := by
  rw [formula_cell]
  exact live γ

theorem store_typed :
    CDer (specs ℕ) (eff ℕ) (ax ℕ) (.reg .part keep (store.emb (thr ℕ)) cell Fx.one) :=
  Proofs.store_typed

/-- Every typing at this grade requires the region effect transfer rule. -/
theorem needs_transfer {R : CRule → Prop} {μ : Mode}
    (d : CDerOn (specs ℕ) (eff ℕ) (ax ℕ) R (.reg μ keep (store.emb (thr ℕ)) cell Fx.one)) :
    R .eqEffectReg :=
  Proofs.needs_transfer d

theorem no_alloc : NoAlloc store := by
  simp [NoAlloc, ConcurrentSyntax.Within, store, block, target, jump]

theorem inline_store (b : Bool) :
    CDer (specs ℕ) (eff ℕ) (ax ℕ) (.eqReg b keep (store.emb (thr ℕ)) (inlined.emb (thr ℕ)) cell) ∧
    CDer (specs ℕ) (eff ℕ) (ax ℕ) (.reg .part keep (inlined.emb (thr ℕ)) cell Fx.one) :=
  inline_after (t := target) (r := jump) no_alloc store_typed

theorem fold_block : ConcurrentSyntax.BasicEq store simplified :=
  .op_congr (by decide) _ (.refl _) (.trans (by decide) (.slet_beta (by decide) _ _)
    (.app_congr (by decide) (.fst_pair (by decide) _ _) (.refl _)))

/-- Inline and fold the projection at the original cell exit and grade. -/
theorem simplify_store (b : Bool) :
    CDer (specs ℕ) (eff ℕ) (ax ℕ) (.eqReg b keep (store.emb (thr ℕ)) (simplified.emb (thr ℕ)) cell) ∧
    CDer (specs ℕ) (eff ℕ) (ax ℕ) (.reg .part keep (simplified.emb (thr ℕ)) cell Fx.one) :=
  rewrite_heap fold_block no_alloc store_typed

end Silmaril.SSA.RestrictiveExits.Cell
