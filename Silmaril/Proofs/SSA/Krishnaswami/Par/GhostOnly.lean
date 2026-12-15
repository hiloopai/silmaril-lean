module

public import Silmaril.SSA.Krishnaswami.Par.GhostOnly.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/GhostOnly.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

section Sets

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {A W : Type*} [Nominal 𝔸 A] [NomSepAlg 𝔸 W]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem Fam.Determinate.proof_smul {𝓟 : Fam 𝔸 A W} (h : 𝓟.Determinate) (π : FinPerm 𝔸) :
    (π • 𝓟).Determinate := by
  intro w w₁ p₁ w₂ p₂ a₁ a₂ h1 h2 h3 h4
  rw [Fam.smul_sat, Set.mem_smul_set_iff_inv_smul_mem] at h3 h4
  obtain ⟨e1, e2⟩ := h (NomSepAlg.join_smul π⁻¹ h1) (NomSepAlg.join_smul π⁻¹ h2) h3 h4
  exact ⟨smul_left_cancel _ e1, smul_left_cancel _ e2⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem Fam.Functional.proof_smul {𝓟 : Fam 𝔸 A W} (h : 𝓟.Functional) (π : FinPerm 𝔸) :
    (π • 𝓟).Functional := by
  intro w w₁ p₁ w₂ p₂ a₁ a₂ h1 h2 h3 h4
  rw [Fam.smul_sat, Set.mem_smul_set_iff_inv_smul_mem] at h3 h4
  exact smul_left_cancel _ (h (NomSepAlg.join_smul π⁻¹ h1) (NomSepAlg.join_smul π⁻¹ h2) h3 h4)

end Sets

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}

omit [DecidableEq 𝔸] [Infinite 𝔸] [∀ k, Nominal 𝔸 (S₀.Ret k)] in
theorem TStep.proof_smul {a : (ghostSig 𝔸 S₀ El W).Act} (h : TStep 𝔸 S₀ El W a) (π : FinPerm 𝔸) :
    TStep 𝔸 S₀ El W (π • a) := by
  obtain ⟨k, v⟩ := a
  rcases k with k | (s | s | s | _)
  · trivial
  · trivial
  · exact Fam.Determinate.proof_smul (𝓟 := (v : Fam 𝔸 (El s) W)) h π
  · exact Fam.Functional.proof_smul (𝓟 := (v : Fam 𝔸 (El s) W)) h π
  · trivial

theorem GAct.proof_tStep {a : (ghostSig 𝔸 S₀ El W).Act} (h : GAct El M₀ a) : TStep 𝔸 S₀ El W a := by
  cases h with
  | loc h =>
    cases h with
    | base a ha => trivial
    | exhale 𝓟 hd => exact hd
    | observe 𝓟 hf => exact hf
    | new => trivial
  | inhale 𝓟 => trivial

theorem TStep.proof_gAct (hL : ∀ a, M₀.LocalAct a) {a : (ghostSig 𝔸 S₀ El W).Act}
    (h : TStep 𝔸 S₀ El W a) : GAct El M₀ a := by
  obtain ⟨k, v⟩ := a
  rcases k with k | (s | s | s | _)
  · exact GAct.loc (GLocal.base ⟨k, v⟩ (hL ⟨k, v⟩))
  · exact GAct.inhale v
  · exact GAct.loc (GLocal.exhale v h)
  · exact GAct.loc (GLocal.observe v h)
  · exact GAct.loc GLocal.new

end Machine

end SSA
