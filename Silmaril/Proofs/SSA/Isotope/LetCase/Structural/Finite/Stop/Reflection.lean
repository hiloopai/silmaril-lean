module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Defs
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Extensional
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Normalize
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Model

/-! # Reflection at layered contexts -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open scoped LetSeq.StraightLine.Structural

variable {α Φ : Type} [HasTy Φ (Ty α)]
set_option backward.isDefEq.respectTransparency false

/-- Each slot of an atomic context as its own symbolic variable. -/
noncomputable def idAssignment {n : Nat} {Δ : BoundCtx (Ty α) n} (h : Atomic Δ) : Assignment Δ Δ :=
  fun i => cast (congrArg (Symbol Δ) (h i).choose_spec.symm)
    (Symbol.var i (h i).choose (h i).choose_spec)

omit [HasTy Φ (Ty α)] in
private theorem cast_symbol_term {n : Nat} {Δ : BoundCtx (Ty α) n} {A B : Ty α} (e : A = B)
    (v : Symbol Δ A) : (cast (congrArg (Symbol Δ) e) v).term = (v.term : Tm Empty Φ n) := by
  subst e
  rfl

omit [HasTy Φ (Ty α)] in
theorem idAssignment_terms {n : Nat} {Δ : BoundCtx (Ty α) n} (h : Atomic Δ) :
    (idAssignment h).terms (Φ := Φ) = Tm.bv := by
  funext i
  exact cast_symbol_term (h i).choose_spec.symm (Symbol.var i (h i).choose (h i).choose_spec)

/-- Equal runs at the canonical environment reflect at an atomic context. -/
theorem reflect_atomic_proof (replies : RepliesAtomFree α Φ) {n : Nat} {Δ : BoundCtx (Ty α) n}
    (hΔ : Atomic Δ) {t u : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ Δ t A) (e : Derivation Φ Γ₀ Δ u A)
    (eq : prun d (atomEnv hΔ) = prun e (atomEnv hΔ)) : AbortEquiv false Γ₀ Δ t u A := by
  have nd := normalize_proof d (idAssignment hΔ)
  have ne := normalize_proof e (idAssignment hΔ)
  rw [idAssignment_terms, Tm.bsubst_id] at nd ne
  obtain ⟨_, p, hp⟩ := nd
  obtain ⟨_, q, hq⟩ := ne
  have heads := (prun_of_abortEquiv d p.typing hp (atomEnv hΔ)).symm.trans
    (eq.trans (prun_of_abortEquiv e q.typing hq (atomEnv hΔ)))
  exact hp.trans ((p.reflect hΔ replies q heads).trans (AbortEquiv.symm hq))

private theorem reflect_slot {n : Nat} {β : BoundCtx (Ty α) n} {t u : Tm Empty Φ (n + 1)}
    {X D : Ty α} (free : AtomFree X)
    (reflect : ∀ {t u : Tm Empty Φ n}, (d : Derivation Φ Γ₀ β t D) → (e : Derivation Φ Γ₀ β u D) →
      (∀ ρ : BoundEnv (Val α) β, prun d ρ = prun e ρ) → AbortEquiv false Γ₀ β t u D)
    (d : Derivation Φ Γ₀ (β.snoc X) t D) (e : Derivation Φ Γ₀ (β.snoc X) u D)
    (eq : ∀ ρ : BoundEnv (Val α) (β.snoc X), prun d ρ = prun e ρ) :
    AbortEquiv false Γ₀ (β.snoc X) t u D := by
  apply constructor_ext X free d.toHasType e.toHasType
  intro x
  obtain ⟨dx⟩ := Derivation.ofHasType (d.toHasType.instantiate x.derivation.toHasType)
  obtain ⟨ex⟩ := Derivation.ofHasType (e.toHasType.instantiate x.derivation.toHasType)
  apply reflect dx ex
  intro ρ
  exact (prun_instantiate d x dx (LocallyNameless.Refinement.refl dx.toHasType) ρ).symm.trans
    ((eq (ρ.snoc x.value)).trans (prun_instantiate e x ex (LocallyNameless.Refinement.refl ex.toHasType) ρ))

/-- Equal pending-request runs at every input reflect into the repaired
equations, at any layered bound context, when replies are atom-free. -/
theorem reflect_proof (replies : RepliesAtomFree α Φ) {n : Nat} {β : BoundCtx (Ty α) n}
    (layered : Layered β) {t u : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ β t A) (e : Derivation Φ Γ₀ β u A)
    (eq : ∀ ρ : BoundEnv (Val α) β, prun d ρ = prun e ρ) : AbortEquiv false Γ₀ β t u A := by
  induction layered generalizing A with
  | atomic h => exact reflect_atomic_proof replies h d e (eq _)
  | snoc _ hX ih => exact reflect_slot hX (fun d₀ e₀ eq₀ => ih d₀ e₀ eq₀) d e eq

end Silmaril.Isotope.LetCase.Structural.Finite.Stop
