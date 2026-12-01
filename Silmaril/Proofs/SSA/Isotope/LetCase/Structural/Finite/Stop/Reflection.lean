module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Defs
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Extensional
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Normalize
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Model
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Shape
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Exchange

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
theorem reflect_atomic_proof {n : Nat} {Δ : BoundCtx (Ty α) n}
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
  exact hp.trans ((p.reflect q (atomEnv hΔ) (atomEnv_separated hΔ) n (atomEnv_bounded hΔ)
    heads).trans (AbortEquiv.symm hq))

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
equations, at any layered bound context. -/
theorem reflect_proof {n : Nat} {β : BoundCtx (Ty α) n}
    (layered : Layered β) {t u : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ β t A) (e : Derivation Φ Γ₀ β u A)
    (eq : ∀ ρ : BoundEnv (Val α) β, prun d ρ = prun e ρ) : AbortEquiv false Γ₀ β t u A := by
  induction layered generalizing A with
  | atomic h => exact reflect_atomic_proof h d e (eq _)
  | snoc _ hX ih => exact reflect_slot hX (fun d₀ e₀ eq₀ => ih d₀ e₀ eq₀) d e eq

/-- Repaired equality is reflected along the exchange of a slot to the newest
position. -/
private theorem unexchange {n : Nat} {Γ : BoundCtx (Ty α) (n + 1)} (k : Fin (n + 1))
    {t u : Tm Empty Φ (n + 1)} {A : Ty α}
    (h : AbortEquiv false Γ₀ ((removeSlot Γ k).snoc (Γ.get k))
      (t.rename (exchange Γ k).toFun) (u.rename (exchange Γ k).toFun) A) :
    AbortEquiv false Γ₀ Γ t u A := by
  have back := abortEquiv_rename h (exchangeInv Γ k)
  have id_t : (t.rename (exchange Γ k).toFun).rename (exchangeInv Γ k).toFun = t := by
    rw [Tm.rename_comp]
    exact (Tm.rename_congr (fun i => exchange_back_to Γ k i) t).trans (Tm.rename_id t)
  have id_u : (u.rename (exchange Γ k).toFun).rename (exchangeInv Γ k).toFun = u := by
    rw [Tm.rename_comp]
    exact (Tm.rename_congr (fun i => exchange_back_to Γ k i) u).trans (Tm.rename_id u)
  rwa [id_t, id_u] at back

private theorem reflect_count : ∀ (c : Nat) {n : Nat} {Γ : BoundCtx (Ty α) n}, nonAtoms Γ = c →
    ∀ {t u : Tm Empty Φ n} {A : Ty α} (d : Derivation Φ Γ₀ Γ t A) (e : Derivation Φ Γ₀ Γ u A),
      (∀ ρ : BoundEnv (Val α) Γ, prun d ρ = prun e ρ) → AbortEquiv false Γ₀ Γ t u A := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro n Γ hc t u A d e eq
    by_cases zero : c = 0
    · exact reflect_atomic_proof (atomic_of_nonAtoms (hc.trans zero)) d e (eq _)
    · cases Γ with
      | nil => simp [nonAtoms] at hc; omega
      | @snoc m β B =>
        obtain ⟨k, hk⟩ := exists_nonAtom (β.snoc B) (by omega)
        have fewer := nonAtoms_removeSlot (β.snoc B) k hk
        apply unexchange k
        apply shape_ext _ (d.rename (exchange _ k)).toHasType (e.rename (exchange _ k)).toHasType
        intro s
        obtain ⟨dopen⟩ := Derivation.ofHasType (s.open_typed (d.rename (exchange _ k)).toHasType)
        obtain ⟨eopen⟩ := Derivation.ofHasType (s.open_typed (e.rename (exchange _ k)).toHasType)
        refine ih (nonAtoms (s.extend (removeSlot (β.snoc B) k)).2) ?_ rfl dopen eopen ?_
        · rw [nonAtoms_extend]
          omega
        · intro ρ
          rw [prun_open_pull s _ dopen, prun_open_pull s _ eopen, prun_rename_pull,
            prun_rename_pull, eq]

/-- Equal pending-request runs at every input reflect into the repaired
equations, at every bound context. -/
theorem reflect_general_proof {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ Γ t A) (e : Derivation Φ Γ₀ Γ u A)
    (eq : ∀ ρ : BoundEnv (Val α) Γ, prun d ρ = prun e ρ) : AbortEquiv false Γ₀ Γ t u A :=
  reflect_count _ rfl d e eq

end Silmaril.Isotope.LetCase.Structural.Finite.Stop
