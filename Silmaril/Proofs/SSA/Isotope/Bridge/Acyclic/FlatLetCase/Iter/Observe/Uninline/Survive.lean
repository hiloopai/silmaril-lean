module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Uninline.Defs
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Permute.Rows

/-! # Proofs: certificates survive reindexing -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

variable {Φ : Type} {b₁ b₂ exits : Nat}

theorem reindex_bsubst (σ : Fin b₁ → Fin b₂) : ∀ {n m : Nat}
    (τ : Fin n → LetCase.LocallyNameless.Tm Empty Φ m) (K : Flat Φ (b₁ + exits) n),
    (K.bsubst τ).reindex σ = (K.reindex σ).bsubst τ
  | _, _, _, .br _ _ => rfl
  | _, _, τ, .let₁ a b => by simp only [Flat.bsubst, Flat.reindex, reindex_bsubst σ _ b]
  | _, _, τ, .let₂ a b => by simp only [Flat.bsubst, Flat.reindex, reindex_bsubst σ _ b]
  | _, _, τ, .case e l r => by simp only [Flat.bsubst, Flat.reindex, reindex_bsubst σ _ l, reindex_bsubst σ _ r]

theorem reindex_inlineAt (σ : Fin b₁ → Fin b₂) (K : Flat Φ (b₁ + exits) 1) :
    ∀ {m : Nat} (s : Flat Φ (1 + exits) m), (Flat.inlineAt K s).reindex σ = Flat.inlineAt (K.reindex σ) s
  | _, .br i a => by
    by_cases h : i.val = 0
    · simp only [Flat.inlineAt, h, ↓reduceDIte, Flat.reindex, reindex_bsubst]
    · have h' : ¬ b₁ + (i.val - 1) < b₁ := by omega
      simp only [Flat.inlineAt, h, ↓reduceDIte, Flat.reindex, reindexLabel, h']
      congr 2
      exact Fin.ext (by simp)
  | _, .let₁ a b => by simp only [Flat.inlineAt, Flat.reindex, reindex_inlineAt σ K b]
  | _, .let₂ a b => by simp only [Flat.inlineAt, Flat.reindex, reindex_inlineAt σ K b]
  | _, .case e l r => by simp only [Flat.inlineAt, Flat.reindex, reindex_inlineAt σ K l, reindex_inlineAt σ K r]

theorem opFree_reindex (σ : Fin b₁ → Fin b₂) :
    ∀ {m : Nat} (f : Flat Φ (b₁ + exits) m), Flat.opFree (f.reindex σ) = Flat.opFree f
  | _, .br _ _ => rfl
  | _, .let₁ a b => by simp only [Flat.reindex, Flat.opFree, opFree_reindex σ b]
  | _, .let₂ a b => by simp only [Flat.reindex, Flat.opFree, opFree_reindex σ b]
  | _, .case e l r => by simp only [Flat.reindex, Flat.opFree, opFree_reindex σ l, opFree_reindex σ r]

/-- **One-request blocks stay one-request after reindexing.** -/
theorem oneRequestBlock_reindex (σ : Fin b₁ → Fin b₂) {m : Nat} (f : Flat Φ (b₁ + exits) m) :
    oneRequestBlock (f.reindex σ) = oneRequestBlock f := by
  match f with
  | .let₁ (.op _ x) k => simp only [Flat.reindex, oneRequestBlock, opFree_reindex]
  | .let₁ (.fv _) _ | .let₁ (.bv _) _ | .let₁ (.let₁ _ _) _ | .let₁ .unit _ | .let₁ (.pair _ _) _
  | .let₁ (.let₂ _ _) _ | .let₁ (.inl _) _ | .let₁ (.inr _) _ | .let₁ (.case _ _ _) _ | .let₁ (.abort _) _ => rfl
  | .br _ _ | .let₂ _ _ | .case _ _ _ => rfl

variable {α : Type} [HasTy Φ (Ty α)] {R₁ : Fin b₁ → Ty α} {R₂ : Fin b₂ → Ty α} {D : Fin exits → Ty α}
  (σ : Fin b₁ → Fin b₂) (hσ : ∀ i, R₂ (σ i) = R₁ i)

namespace RowChain

/-- **Untouched inlined rows stay inlined**: the reindexed chain's code is the
reindexed inlined block. -/
theorem code_reindex : ∀ {A : Ty α} (c : RowChain Φ R₁ D A), (c.reindex σ hσ).code = c.code.reindex σ
  | _, .last _ => rfl
  | _, .cons _ _ rest => by
    simp only [RowChain.reindex, RowChain.code, code_reindex rest, reindex_inlineAt]

theorem mids_reindex : ∀ {A : Ty α} (c : RowChain Φ R₁ D A), (c.reindex σ hσ).mids = c.mids
  | _, .last _ => rfl
  | _, .cons _ _ rest => by simp only [RowChain.reindex, RowChain.mids, mids_reindex rest]

theorem lastSeg_reindex : ∀ {A : Ty α} (c : RowChain Φ R₁ D A), (c.reindex σ hσ).lastSeg = c.lastSeg.reindex σ
  | _, .last _ => rfl
  | _, .cons _ _ rest => lastSeg_reindex rest

theorem oneRequest_reindex {A : Ty α} (c : RowChain Φ R₁ D A) (h : c.OneRequest) : (c.reindex σ hσ).OneRequest :=
  ⟨by rw [mids_reindex]; exact h.1, by rw [lastSeg_reindex, oneRequestBlock_reindex]; exact h.2⟩

theorem enum_reindex : ∀ {A : Ty α} (c : RowChain Φ R₁ D A), c.Enum → (c.reindex σ hσ).Enum
  | _, .last _, _ => trivial
  | _, .cons _ _ rest, h => ⟨h.1, enum_reindex rest h.2⟩

end RowChain

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
