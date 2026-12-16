module

public import Silmaril.SSA.KrishnaswamiDesignations.Ref.Term.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Ref/Term.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

universe u

namespace SSA.Designated

open _root_.SSA.Ref

open Nom

namespace Ref

-- `I♭` is the interpretation of a model `I` with a machine (`I.toInterpretation`).
local postfix:max "♭" => Model.toInterpretation

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {W : Type} [NomSepAlg 𝔸 W]

namespace RTm

variable {I : Model 𝔸 𝒟 W}

theorem proof_den_smul (π : FinPerm 𝔸) : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} → (t : RTm I♭ Γ l P) →
    (γ : I.env Γ) → SemRel I π l P (t.den γ) (t.den (π • γ))
  | _, _, _, .stoup, _ => fun e => Tree.smul_ret π e
  | _, _, _, .fst t, γ => fun e => proof_den_smul π t γ (.inl e)
  | _, _, _, .snd t, γ => fun e => proof_den_smul π t γ (.inr e)
  | _, _, _, .pair t s, γ => fun e =>
      match e with
      | .inl e => proof_den_smul π t γ e
      | .inr e => proof_den_smul π s γ e
  | _, _, _, .top, _ => fun e => e.elim
  | _, _, _, .lam r, γ => fun a => proof_den_smul π r (γ, a)
  | _, _, _, .fix s t, γ => fun e => by
      simp only [den]
      rw [Tree.smul_bind, Tree.smul_dagger π (proof_den_smul π t γ) e]
      congr 1
      funext x
      have := proof_den_smul π s γ (π⁻¹ • x)
      rw [smul_inv_smul] at this
      exact this
  | _, _, _, .app t v, γ => by
      simp only [den]
      rw [I.val_smul]
      exact proof_den_smul π t γ _
  | _, _, _, .let_ v r, γ => by
      simp only [den]
      rw [I.val_smul]
      exact proof_den_smul π r (γ, I.val v γ)
  | _, _, _, .op f v r, γ => by
      simp only [den]
      show π • Tree.bind _ _ = _
      rw [Tree.smul_bind, I.smul_act, I.val_smul]
      congr 1
      funext a
      have := proof_den_smul π r (γ, π⁻¹ • a)
      show π • den r (γ, π⁻¹ • a) = den r (π • γ, a)
      rw [this]
      show den r (π • γ, π • π⁻¹ • a) = _
      rw [smul_inv_smul]
  | _, _, _, .letpair v r, γ => by
      simp only [den]
      rw [I.val_smul]
      exact proof_den_smul π r ((γ, (I.val v γ).1), (I.val v γ).2)
  | _, _, _, .case v r₁ r₂, γ => by
      simp only [den]
      rw [I.val_smul]
      cases h : I.val v γ with
      | inl a => exact proof_den_smul π r₁ (γ, a)
      | inr b => exact proof_den_smul π r₂ (γ, b)
  | _, _, _, .abort v, γ => (I.val v γ).elim
  | _, _, .lab _, .slet t u, γ => fun e => by
      simp only [den]
      rw [Tree.smul_bind, proof_den_smul π u γ e]
      congr 1
      funext x
      have := proof_den_smul π t γ (π⁻¹ • x)
      rw [smul_inv_smul] at this
      exact this
  | _, _, .reg, .slet t u, γ => by
      simp only [den]
      show π • Tree.bind _ _ = _
      rw [Tree.smul_bind, proof_den_smul π u γ]
      congr 1
      funext x
      have := proof_den_smul π t γ (π⁻¹ • x)
      rw [smul_inv_smul] at this
      exact this
  | _, _, _, .inhale A P r, γ => by
      simp only [den]
      show π • Tree.bind _ _ = _
      rw [Tree.smul_bind, I.smul_inhale, P.fam_smul]
      congr 1
      funext a
      have := proof_den_smul π r (γ, π⁻¹ • a)
      show π • den r (γ, π⁻¹ • a) = den r (π • γ, a)
      rw [this]
      show den r (π • γ, π • π⁻¹ • a) = _
      rw [smul_inv_smul]
  | _, _, _, .exhale A P r, γ => by
      simp only [den]
      show π • Tree.bind _ _ = _
      rw [Tree.smul_bind, I.smul_exhale, P.fam_smul]
      congr 1
      funext a
      have := proof_den_smul π r (γ, π⁻¹ • a)
      show π • den r (γ, π⁻¹ • a) = den r (π • γ, a)
      rw [this]
      show den r (π • γ, π • π⁻¹ • a) = _
      rw [smul_inv_smul]
  | _, _, _, .observe A P r, γ => by
      simp only [den]
      show π • Tree.bind _ _ = _
      rw [Tree.smul_bind, I.smul_observe, P.fam_smul]
      congr 1
      funext a
      have := proof_den_smul π r (γ, π⁻¹ • a)
      show π • den r (γ, π⁻¹ • a) = den r (π • γ, a)
      rw [this]
      show den r (π • γ, π • π⁻¹ • a) = _
      rw [smul_inv_smul]
  | _, _, _, .new r, γ => by
      simp only [den]
      show π • Tree.bind _ _ = _
      rw [Tree.smul_bind, I.smul_new]
      congr 1
      funext a
      have := proof_den_smul π r (γ, I.ofName (π⁻¹ • a))
      show π • den r (γ, I.ofName (π⁻¹ • a)) = den r (π • γ, I.ofName a)
      rw [this]
      show den r (π • γ, π • I.ofName (π⁻¹ • a)) = _
      rw [← I.ofName_smul]
      show den r (π • γ, I.ofName (π • π⁻¹ • a)) = _
      rw [smul_inv_smul]
  | _, _, _, .par r₁ r₂ r, γ => by
      simp only [den]
      show π • Tree.bind _ _ = _
      have h₁ : π • den r₁ γ = den r₁ (π • γ) := proof_den_smul π r₁ γ
      have h₂ : π • den r₂ γ = den r₂ (π • γ) := proof_den_smul π r₂ γ
      rw [Tree.smul_bind, I.sch.smul_inter, h₁, h₂]
      congr 1
      funext p
      have := proof_den_smul π r ((γ, π⁻¹ • p.1), π⁻¹ • p.2)
      show π • den r ((γ, π⁻¹ • p.1), π⁻¹ • p.2) = den r ((π • γ, p.1), p.2)
      rw [this]
      show den r ((π • γ, π • π⁻¹ • p.1), π • π⁻¹ • p.2) = _
      rw [smul_inv_smul, smul_inv_smul]

end RTm

end Ref

end SSA.Designated
