module

public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Permute

/-! # Proofs: relabeling keeps inlined rows inlined and one-request blocks one-request -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

variable {Φ : Type} {blocks exits : Nat}

theorem relabel_bsubst (ρ : Fin blocks → Fin blocks) : ∀ {n m : Nat}
    (σ : Fin n → LetCase.LocallyNameless.Tm Empty Φ m) (K : Flat Φ (blocks + exits) n),
    (K.bsubst σ).relabel ρ = (K.relabel ρ).bsubst σ
  | _, _, _, .br _ _ => rfl
  | _, _, σ, .let₁ a b => by simp only [Flat.bsubst, Flat.relabel, relabel_bsubst ρ _ b]
  | _, _, σ, .let₂ a b => by simp only [Flat.bsubst, Flat.relabel, relabel_bsubst ρ _ b]
  | _, _, σ, .case e l r => by simp only [Flat.bsubst, Flat.relabel, relabel_bsubst ρ _ l, relabel_bsubst ρ _ r]

theorem relabel_inlineAt (ρ : Fin blocks → Fin blocks) (K : Flat Φ (blocks + exits) 1) :
    ∀ {m : Nat} (s : Flat Φ (1 + exits) m), (Flat.inlineAt K s).relabel ρ = Flat.inlineAt (K.relabel ρ) s
  | _, .br i a => by
    by_cases h : i.val = 0
    · simp only [Flat.inlineAt, h, ↓reduceDIte, Flat.relabel, relabel_bsubst]
    · have h' : ¬ blocks + (i.val - 1) < blocks := by omega
      simp only [Flat.inlineAt, h, ↓reduceDIte, Flat.relabel, relabelLabel, h']
  | _, .let₁ a b => by simp only [Flat.inlineAt, Flat.relabel, relabel_inlineAt ρ K b]
  | _, .let₂ a b => by simp only [Flat.inlineAt, Flat.relabel, relabel_inlineAt ρ K b]
  | _, .case e l r => by simp only [Flat.inlineAt, Flat.relabel, relabel_inlineAt ρ K l, relabel_inlineAt ρ K r]

theorem opFree_relabel (ρ : Fin blocks → Fin blocks) :
    ∀ {m : Nat} (f : Flat Φ (blocks + exits) m), Flat.opFree (f.relabel ρ) = Flat.opFree f
  | _, .br _ _ => rfl
  | _, .let₁ a b => by simp only [Flat.relabel, Flat.opFree, opFree_relabel ρ b]
  | _, .let₂ a b => by simp only [Flat.relabel, Flat.opFree, opFree_relabel ρ b]
  | _, .case e l r => by simp only [Flat.relabel, Flat.opFree, opFree_relabel ρ l, opFree_relabel ρ r]

/-- **One-request blocks stay one-request after relabeling.** -/
theorem oneRequestBlock_relabel (ρ : Fin blocks → Fin blocks) {m : Nat} (f : Flat Φ (blocks + exits) m) :
    oneRequestBlock (f.relabel ρ) = oneRequestBlock f := by
  match f with
  | .let₁ (.op _ x) k => simp only [Flat.relabel, oneRequestBlock, opFree_relabel]
  | .let₁ (.fv _) _ | .let₁ (.bv _) _ | .let₁ (.let₁ _ _) _ | .let₁ .unit _ | .let₁ (.pair _ _) _
  | .let₁ (.let₂ _ _) _ | .let₁ (.inl _) _ | .let₁ (.inr _) _ | .let₁ (.case _ _ _) _ | .let₁ (.abort _) _ => rfl
  | .br _ _ | .let₂ _ _ | .case _ _ _ => rfl

variable {α : Type} [HasTy Φ (Ty α)]

namespace RowChain

variable {R : Fin blocks → Ty α} {D : Fin exits → Ty α} (π : Equiv.Perm (Fin blocks))

/-- **The inlined row is relabeled as a whole.** -/
theorem code_relabel : ∀ {A : Ty α} (c : RowChain Φ R D A), (c.relabel π).code = c.code.relabel π.symm
  | _, .last _ => rfl
  | _, .cons _ _ rest => by
    simp only [RowChain.relabel, RowChain.code, code_relabel rest, relabel_inlineAt]

theorem mids_relabel : ∀ {A : Ty α} (c : RowChain Φ R D A), (c.relabel π).mids = c.mids
  | _, .last _ => rfl
  | _, .cons _ _ rest => by simp only [RowChain.relabel, RowChain.mids, mids_relabel rest]

theorem lastSeg_relabel : ∀ {A : Ty α} (c : RowChain Φ R D A), (c.relabel π).lastSeg = c.lastSeg.relabel π.symm
  | _, .last _ => rfl
  | _, .cons _ _ rest => lastSeg_relabel rest

/-- **Newly placed rows keep their one-request segments.** -/
theorem oneRequest_relabel {A : Ty α} (c : RowChain Φ R D A) (h : c.OneRequest) : (c.relabel π).OneRequest :=
  ⟨by rw [mids_relabel]; exact h.1, by rw [lastSeg_relabel, oneRequestBlock_relabel]; exact h.2⟩

theorem enum_relabel : ∀ {A : Ty α} (c : RowChain Φ R D A), c.Enum → (c.relabel π).Enum
  | _, .last _, _ => trivial
  | _, .cons _ _ rest, h => ⟨h.1, enum_relabel rest h.2⟩

end RowChain

namespace RowChain

variable {R : Fin blocks → Ty α} {D : Fin exits → Ty α}

theorem code_cast {A : Ty α} : ∀ {A' : Ty α} (h : A = A') (c : RowChain Φ R D A), (c.cast h).code = c.code
  | _, rfl, _ => rfl

theorem oneRequest_cast {A : Ty α} : ∀ {A' : Ty α} (h : A = A') (c : RowChain Φ R D A),
    c.OneRequest → (c.cast h).OneRequest
  | _, rfl, _, hc => hc

theorem enum_cast {A : Ty α} : ∀ {A' : Ty α} (h : A = A') (c : RowChain Φ R D A), c.Enum → (c.cast h).Enum
  | _, rfl, _, hc => hc

end RowChain

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
