module

public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Uninline.Survive

/-! # Proofs: row certificates after reifying row `0` -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open SSA.FiniteSum (append)

variable {α Φ : Type} [HasTy Φ (Ty α)] {n exits : Nat} {D : Fin exits → Ty α} {R : Fin (n + 1) → Ty α}
  {chain : ∀ j, RowChain Φ R D (R j)} {M : Ty α} {s : Flat Φ (1 + exits) 1}

theorem uninlineChain_code {g : FiniteCFG Φ (n + 1) exits 0} (hblock : ∀ j, g.block j = (chain j).code)
    (ws : Body Φ (append ![M] D) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R 0)) s) (rest : RowChain Φ R D M)
    (j : Fin (n + 1 + 1)) : (g.uninline0 s rest.code).block j = (uninlineChain chain ws rest j).code := by
  by_cases h₁ : j.val = n + 1
  · simp [uninlineChain, FiniteCFG.uninline0, h₁, RowChain.cast_code, RowChain.code_reindex]
  · by_cases h₀ : j.val = 0
    · have hj : j = 0 := Fin.ext h₀
      subst hj
      simp [uninlineChain, FiniteCFG.uninline0, RowChain.cast_code, RowChain.code]
    · have hj : j ≠ 0 := fun h => h₀ (by simp [h])
      simp [uninlineChain, FiniteCFG.uninline0, h₁, h₀, hj, RowChain.cast_code, RowChain.code_reindex, hblock]

theorem uninlineChain_oneRequest (hone : ∀ j, (chain j).OneRequest)
    (ws : Body Φ (append ![M] D) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R 0)) s) (rest : RowChain Φ R D M)
    (hc : chain 0 = .cons M ws rest) (j : Fin (n + 1 + 1)) : (uninlineChain chain ws rest j).OneRequest := by
  have h := hone 0
  rw [hc] at h
  by_cases h₁ : j.val = n + 1
  · simp only [uninlineChain, h₁, ↓reduceDIte]
    exact RowChain.cast_oneRequest _ _ (RowChain.oneRequest_reindex _ _ _
      ⟨fun t ht => h.1 t (List.mem_cons_of_mem _ ht), h.2⟩)
  · by_cases h₀ : j.val = 0
    · simp only [uninlineChain, h₀, ↓reduceDIte]
      refine RowChain.cast_oneRequest _ _ ⟨fun t ht => by simp [RowChain.mids] at ht, ?_⟩
      show oneRequestBlock (s.reindex _) = true
      rw [oneRequestBlock_reindex]
      exact h.1 s (List.mem_cons_self ..)
    · simp only [uninlineChain, h₁, h₀, ↓reduceDIte]
      exact RowChain.cast_oneRequest _ _ (RowChain.oneRequest_reindex _ _ _ (hone _))

theorem uninlineChain_enum (henum : ∀ j, (chain j).Enum)
    (ws : Body Φ (append ![M] D) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R 0)) s) (rest : RowChain Φ R D M)
    (hc : chain 0 = .cons M ws rest) (j : Fin (n + 1 + 1)) : (uninlineChain chain ws rest j).Enum := by
  have h := henum 0
  rw [hc] at h
  by_cases h₁ : j.val = n + 1
  · simp only [uninlineChain, h₁, ↓reduceDIte]
    exact RowChain.cast_enum _ _ (RowChain.enum_reindex _ _ _ h.2)
  · by_cases h₀ : j.val = 0
    · simp only [uninlineChain, h₀, ↓reduceDIte]
      exact RowChain.cast_enum _ _ trivial
    · simp only [uninlineChain, h₁, h₀, ↓reduceDIte]
      exact RowChain.cast_enum _ _ (RowChain.enum_reindex _ _ _ (henum _))

theorem uninlineRows_enum (hrow : ∀ j, IsEnum (R j)) (henum : ∀ j, (chain j).Enum)
    (ws : Body Φ (append ![M] D) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R 0)) s) (rest : RowChain Φ R D M)
    (hc : chain 0 = .cons M ws rest) (j : Fin (n + 1 + 1)) : IsEnum (uninlineRows R M j) := by
  have h := henum 0
  rw [hc] at h
  by_cases hj : j.val < n + 1
  · simp only [uninlineRows, hj, ↓reduceDIte]
    exact hrow _
  · simp only [uninlineRows, hj, ↓reduceDIte]
    exact h.1

section Depths

variable (chain) (ws : Body Φ (append ![M] D) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R 0)) s)
  (rest : RowChain Φ R D M)

theorem uninlineChain_last : (uninlineChain chain ws rest (Fin.last (n + 1))).mids = rest.mids := by
  simp [uninlineChain, RowChain.cast_mids, RowChain.mids_reindex]

theorem uninlineChain_zero : (uninlineChain chain ws rest (Fin.castSucc 0)).mids = [] := by
  simp only [uninlineChain, Fin.val_castSucc, Fin.val_zero, show ¬ (0 = n + 1) by omega, ↓reduceDIte]
  rw [RowChain.cast_mids]
  rfl

theorem uninlineChain_succ (i : Fin n) :
    (uninlineChain chain ws rest i.succ.castSucc).mids = (chain i.succ).mids := by
  have h₁ : ¬ (i.succ.castSucc.val = n + 1) := by simp; omega
  have h₀ : ¬ (i.succ.castSucc.val = 0) := by simp
  simp only [uninlineChain, h₁, h₀, ↓reduceDIte, RowChain.cast_mids, RowChain.mids_reindex]
  rfl

end Depths

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
