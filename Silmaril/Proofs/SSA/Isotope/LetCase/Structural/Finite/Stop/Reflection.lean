module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Defs
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Extensional
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Normalize
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Model

/-! # Open reflection for repaired LetCase with possibly empty replies -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open scoped LetSeq.StraightLine.Structural

variable {Φ : Type} [HasTy Φ Types]
set_option backward.isDefEq.respectTransparency false

private theorem normalize_closed {t : Term Φ 0} {A : Types} (d : Derivation Φ Γ₀ .nil t A) :
    Normalizes A t := by
  let ρ : Assignment (.nil : Context 0) := fun i => i.elim0
  have result := normalize_proof d ρ
  have identity : ρ.terms (Φ := Φ) = Tm.bv := funext (fun i => i.elim0)
  rwa [identity, Tm.bsubst_id] at result

private theorem reflect_closed {t u : Term Φ 0} {A : Types}
    (d : Derivation Φ Γ₀ .nil t A) (e : Derivation Φ Γ₀ .nil u A)
    (eq : prun d closedEnv = prun e closedEnv) : AbortEquiv false Γ₀ .nil t u A := by
  obtain ⟨_, p, hp⟩ := normalize_closed d
  obtain ⟨_, q, hq⟩ := normalize_closed e
  have heads := (prun_of_abortEquiv d p.typing hp closedEnv).symm.trans
    (eq.trans (prun_of_abortEquiv e q.typing hq closedEnv))
  exact hp.trans ((p.reflect q heads).trans (AbortEquiv.symm hq))

private theorem reflect_slot {n : Nat} {β : Context n} {t u : Term Φ (n + 1)} {X D : Types}
    (reflect : ∀ {t u : Term Φ n}, (d : Derivation Φ Γ₀ β t D) → (e : Derivation Φ Γ₀ β u D) →
      (∀ ρ : BoundEnv Value β, prun d ρ = prun e ρ) → AbortEquiv false Γ₀ β t u D)
    (d : Derivation Φ Γ₀ (β.snoc X) t D) (e : Derivation Φ Γ₀ (β.snoc X) u D)
    (eq : ∀ ρ : BoundEnv Value (β.snoc X), prun d ρ = prun e ρ) :
    AbortEquiv false Γ₀ (β.snoc X) t u D := by
  apply constructor_ext X d.toHasType e.toHasType
  intro x
  obtain ⟨dx⟩ := Derivation.ofHasType (d.toHasType.instantiate (constructor_typed x))
  obtain ⟨ex⟩ := Derivation.ofHasType (e.toHasType.instantiate (constructor_typed x))
  apply reflect dx ex
  intro ρ
  exact (prun_instantiate d x dx (LocallyNameless.Refinement.refl dx.toHasType) ρ).symm.trans
    ((eq (ρ.snoc x.value)).trans (prun_instantiate e x ex (LocallyNameless.Refinement.refl ex.toHasType) ρ))

/-- Equal pending-request runs at every input reflect into the repaired
equations, at any atom-free bound context. -/
theorem reflect_proof {n : Nat} {β : Context n} {t u : Term Φ n} {A : Types}
    (d : Derivation Φ Γ₀ β t A) (e : Derivation Φ Γ₀ β u A)
    (eq : ∀ ρ : BoundEnv Value β, prun d ρ = prun e ρ) : AbortEquiv false Γ₀ β t u A := by
  induction β generalizing A with
  | nil => exact reflect_closed d e (eq closedEnv)
  | snoc β X ih => exact reflect_slot (fun d₀ e₀ eq₀ => ih d₀ e₀ eq₀) d e eq

end Silmaril.Isotope.LetCase.Structural.Finite.Stop
