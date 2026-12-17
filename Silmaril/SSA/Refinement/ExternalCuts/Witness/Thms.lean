module

public import Silmaril.SSA.Refinement.ExternalCuts.Example.Thms
public import Silmaril.SSA.Refinement.ExternalCuts.Witness.Defs
public import Silmaril.SSA.Refinement.ExternalCuts.Region.Thms

import Silmaril.Proofs.SSA.Refinement.ExternalCuts.Witness

/-!
# A reached external acquire

An independent answer to the question about external cuts in Krishnaswami's T4. The first two pool
steps are the left reply of the standard flip and a fresh fork.
-/

public section

namespace SSA.ExternalCuts.HalfLock

open Designated.Ref Designated.SC Designated.SC.Std
open Nom Pool SepAlg
open scoped ProdAlg

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- The precondition is inhabited at every valuation. -/
theorem input_mem (γ : (model 𝔸).env context) : input γ ∈ n1Pre.sat γ :=
  Proofs.input_mem γ

/-- In any fitting frame, the child reaches its acquire while the parent
is already at bottom. No environment move or change of lock table is needed. -/
theorem mixed_reaches (γ : (model 𝔸).env context) {D : Finset 𝔸}
    (hγ : supp γ ⊆ D) (hp : supp (input γ).1 ⊆ D)
    (E : Pool.Env 𝔸 (Heap 𝔸) (thr 𝔸).Fml ((model 𝔸).lab (.arr .unit))) (q : E.Q)
    (T : Tbl 𝔸 (Heap 𝔸) (thr 𝔸).Fml) (t : 𝔸)
    (hF : Fits (thr 𝔸).sem (Cfg.one T t (mixed.den γ) (input γ).1 none) (E.part q)) :
    ∃ D' σ u r z, (sys (model 𝔸).Mt (thr 𝔸).sem E).Reach
      (D, Cfg.one T t (mixed.den γ) (input γ).1 none, q) (D', σ, q) ∧
      σ.pool.val u = some (acquireN (lockName γ) (releaseN (lockName γ) ⊥), r) ∧
      σ.AtBot ∧ σ.lk = T.lk ∧ FitsAt (thr 𝔸).sem σ (E.part q) z :=
  Proofs.mixed_reaches γ hγ hp E q T t hF

/-- Beside the stationary holder the reached cut is external and is an
actual wait, in a fitting pool with a diverging companion. -/
theorem mixed_waits (γ : (model 𝔸).env context) (s : Finset 𝔸) (t : 𝔸) :
    let ℓ := lockName γ
    let M := (model 𝔸).Mt
    let sem := (thr 𝔸).sem
    let T := heldTbl (W := Heap 𝔸) ℓ (invariant γ)
    let E := Pool.Env.still ((model 𝔸).lab (.arr .unit)) (holder γ)
    let σ₀ := Cfg.one T t (mixed.den γ) (input γ).1 none
    ∃ D D' σ u r z, s ⊆ D ∧ Start E D T t (input γ).1 none PUnit.unit ∧
      Fits sem σ₀ (holder γ) ∧ (sys M sem E).Reach (D, σ₀, PUnit.unit) (D', σ, PUnit.unit) ∧
      FitsAt sem σ (holder γ) z ∧ σ.AtBot ∧
      σ.pool.val u = some (acquireN ℓ (releaseN ℓ ⊥), r) ∧
      External σ (holder γ) u ⟨.inr .acquire, ℓ⟩ ∧ Waits M D' σ z (acquireN ℓ (releaseN ℓ ⊥)) :=
  Proofs.mixed_waits γ s t

/-- The cut fails for every generator predicate, even `nb`. -/
theorem mixed_not_effect (π : Pred) : ¬ RegionCuts π (mixed (𝔸 := 𝔸)) n1Pre :=
  Proofs.mixed_not_effect π

/-- Typed, run-equal regions need not agree on external nonblocking cuts.
The comparison side has the ordinary nonblocking effect as well. -/
theorem counterexample :
    CEqReg (RunOrder.SC.Std.poolEq 𝔸) n1Ty mixed quiet n1Pre ∧
      (∃ ε, Typed (mixed (𝔸 := 𝔸)) ε) ∧
      (∃ ε, Typed (quiet (𝔸 := 𝔸)) ε ∧ ε.has .nb) ∧
      RegionCuts .nb (quiet (𝔸 := 𝔸)) n1Pre ∧ ¬ RegionCuts .nb (mixed (𝔸 := 𝔸)) n1Pre :=
  Proofs.counterexample (𝔸 := 𝔸)

/-- The same choice has nonblocking in the run sense. Its external wait
therefore cannot be made into a joint wait test. -/
theorem mixed_run_nb :
    RegionNb (mixed (𝔸 := 𝔸)) n1Pre ∧ ¬ RegionExposes (mixed (𝔸 := 𝔸)) n1Pre :=
  Proofs.mixed_run_nb (𝔸 := 𝔸)

/-- No external-cut reading between the ordinary nonblocking promise and
the generator test can be invariant under the standard semantic equation. -/
theorem separates (H : Code 𝔸 → Prop)
    (accept : ∀ c ε, Typed c ε → ε.has .nb → H c)
    (check : ∀ c, H c → RegionCuts .nb c n1Pre) : H quiet ∧ ¬ H mixed :=
  Proofs.separates H accept check

end

end SSA.ExternalCuts.HalfLock
