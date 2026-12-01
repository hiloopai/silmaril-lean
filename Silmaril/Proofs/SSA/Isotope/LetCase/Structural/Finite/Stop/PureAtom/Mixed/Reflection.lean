module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Mixed.Model

/-! # Reflection with declared-pure atom results at atomic contexts -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MixedProofs

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt validAt_of_abortEquiv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
  {n : Nat} {Δ : BoundCtx (Ty α) n}
set_option backward.isDefEq.respectTransparency false

/-- Every term at an atomic context replays to a head. -/
theorem pnormalize_atomic (hpa : PureProduct (α := α) (Φ := Φ) pe) (hΔ : Atomic Δ)
    {t : Tm Empty Φ n} {A : Ty α} (d : Derivation Φ Γ₀ Δ t A) : PNormalizes Φ pe Δ A t := by
  have nd := pnormalize hpa d (PureAtomProofs.idAssign (pe := pe) hΔ)
  rwa [PureAtomProofs.idAssign_terms, Tm.bsubst_id] at nd

/-- Equal code-model runs at the canonical inputs reflect at an atomic context. -/
theorem abortEquiv_of_crun (hpa : PureProduct (α := α) (Φ := Φ) pe) (hΔ : Atomic Δ)
    {t u : Tm Empty Φ n} {A : Ty α} (d : Derivation Φ Γ₀ Δ t A) (e : Derivation Φ Γ₀ Δ u A)
    (eq : crun pe d (codeEnv hΔ) = crun pe e (codeEnv hΔ)) : AbortEquiv pe Γ₀ Δ t u A := by
  obtain ⟨_, p, hp⟩ := pnormalize_atomic hpa hΔ d
  obtain ⟨_, q, hq⟩ := pnormalize_atomic hpa hΔ e
  have heads := (crun_of_abortEquiv hpa d p.typing hp _).symm.trans
    (eq.trans (crun_of_abortEquiv hpa e q.typing hq _))
  exact hp.trans
    ((PHead.reflect hpa p q _ (codeEnv_separated hΔ) n (codeEnv_bounded hΔ) heads).trans
    (AbortEquiv.symm hq))

/-- Completeness with declared-pure atom results, at an atomic context. -/
theorem abortEquiv_iff_validAt (hpa : PureProduct (α := α) (Φ := Φ) pe) (hΔ : Atomic Δ)
    {t u : Tm Empty Φ n} {A : Ty α} (d : Derivation Φ Γ₀ Δ t A) (e : Derivation Φ Γ₀ Δ u A) :
    AbortEquiv pe Γ₀ Δ t u A ↔ ValidAt pe d e :=
  ⟨validAt_of_abortEquiv d e,
    fun h => abortEquiv_of_crun hpa hΔ d e (PureAtomProofs.crun_of_validAt hpa h _)⟩

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MixedProofs
