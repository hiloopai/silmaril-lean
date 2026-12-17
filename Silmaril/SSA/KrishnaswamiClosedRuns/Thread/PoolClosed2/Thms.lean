module

public import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolClosed2.Defs
import Silmaril.Proofs.SSA.KrishnaswamiClosedRuns.Thread.PoolClosed2

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolClosed2.lean
   Revision 990f4482dfe327f5a27021e26ae4f34469b577f9.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-closed-runs.md. -/

public section

universe u

namespace SSA

open Nom SepAlg
open scoped Pointwise

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

variable {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X] {σ σ' : St 𝔸 S X} {w w' : W}
  {B : Finset 𝔸}

/-- Count the steps of a finite run to a state satisfying P. -/
theorem PoolReaches.reachN {P : St 𝔸 S X → W → Prop} {σ₁ : St 𝔸 S X} {w₁ : W}
    (h : PoolReaches M σ w σ₁ w₁) (hP : P σ₁ w₁) : ∃ n, PoolReachN M P n σ w :=
  PoolReaches.proof_reachN h hP

/-- Renaming preserves the length of a run to an equivariant predicate. -/
theorem PoolReachN.smul (hE : M.Equivariant) {P : St 𝔸 S X → W → Prop}
    (hP : ∀ (σ : St 𝔸 S X) (w : W) (π : FinPerm 𝔸), P σ w → P (π • σ) (π • w)) {n : ℕ}
    (h : PoolReachN M P n σ w) (π : FinPerm 𝔸) : PoolReachN M P n (π • σ) (π • w) :=
  PoolReachN.proof_smul hE hP h π

/-- Transport reachability of an equivariant predicate along a simulation that only handles names
fresh for F. The endpoint may be renamed. -/
theorem PoolReaches.chain (hE : M.Equivariant) {P : St 𝔸 S X → W → Prop}
    (hP : ∀ (σ : St 𝔸 S X) (w : W) (π : FinPerm 𝔸), P σ w → P (π • σ) (π • w)) {α : Type*}
    (R : St 𝔸 S X → W → α → Prop) (F : α → Finset 𝔸) (T : α → Finset 𝔸 → α → Prop)
    (hstep : ∀ (σ : St 𝔸 S X) (w : W) (a : α) (B : Finset 𝔸) (σ' : St 𝔸 S X) (w' : W),
      R σ w a → PoolStep M σ w B σ' w' → Disjoint B (F a) → ∃ a', T a B a' ∧ R σ' w' a')
    {a : α} {σ₁ : St 𝔸 S X} {w₁ : W} (h : PoolReaches M σ w σ₁ w₁) (hP₁ : P σ₁ w₁)
    (hR : R σ w a) :
    ∃ (B₂ : Finset 𝔸) (σ₂ : St 𝔸 S X) (w₂ : W) (a₂ : α),
      Chain T a B₂ a₂ ∧ R σ₂ w₂ a₂ ∧ P σ₂ w₂ :=
  PoolReaches.proof_chain hE hP R F T hstep h hP₁ hR

end Machine

end SSA
