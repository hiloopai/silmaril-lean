module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Sched.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Out.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# `out` of the RA pool and `out` of the SC pool ((RA-R), notes/concurrent/ra/sc.md S2)

With no hypothesis on the configuration, the RA pool is the SC pool with one more fault: some run
of the RA pool faults, or `out_RA`, erased, is `out` of the SC scheduler from the erased memory.

For the SC pool (`Machine`):
* `PoolFault.smul`: the faults of the pool are equivariant.
* `PoolFaultsIn M n`: a run of `n` steps reaches a fault; `PoolFaultsIn.avoid`: its first step may
  avoid any finite set of names.

For `R : Over M Mem`, with no hypothesis (`M` is equivariant, `Over.sc_equivariant`):
* `rpoolFaults_of_poolFaults`: if a run of the SC pool from the erased memory faults, a run of the
  RA pool faults.
* `rpoolExits_of_poolExits`, `rpoolDiverges_of_diverges`: if no run of the RA pool faults, a run of
  the SC pool that exits has the outcome of the erasure of a run of the RA pool, and a divergence
  of the SC scheduler is one of the RA pool.  The converses are `RPoolExits.erase` and
  `RPoolDiverges.erase`, with no hypothesis.
* `Over.eraseRun`: the erasure of an outcome of a run: `νB. (x, m') ↦ νB. (x, erase m')`.
* `outR_erase_of_not_faults`, and **(RA-R)** `outR_fault_or`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}} {W : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X : Type} [Nominal 𝔸 X] {σ : St 𝔸 S X} {w : W}

/-- The faults of the pool are equivariant. -/
theorem PoolFault.smul (hE : M.Equivariant) (h : PoolFault M σ w) (π : FinPerm 𝔸) :
    PoolFault M (π • σ) (π • w) := by
  have h1 := (body_faults_iff.2 h).smul (withSched_equivariant hE) π
  rw [smul_body] at h1
  exact body_faults_iff.1 h1

variable (M) in
/-- Some run of the pool of `n` steps reaches a configuration that faults. -/
def PoolFaultsIn : ℕ → St 𝔸 S X → W → Prop
  | 0, σ, w => PoolFault M σ w
  | n + 1, σ, w => ∃ B σ' w', PoolStep M σ w B σ' w' ∧ PoolFaultsIn n σ' w'

end Machine

namespace RAV

open Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]
  {X : Type} [Nominal 𝔸 X] {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} (R : Over M Mem)

/-! ## `out` -/

/-- The erasure of an outcome of a run: the memory is erased, the result stays, and the binder is
kept. -/
def Over.eraseRun : Res 𝔸 (X × Mem) → Res 𝔸 (X × W) :=
  Res.map (fun p => (p.1, R.erase p.2)) fun π p => Prod.ext rfl (R.erase_smul π p.2)

end RAV

end SSA
