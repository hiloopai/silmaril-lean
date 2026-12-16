module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Out.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.RA.Out

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Out.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}} {W : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X : Type} [Nominal 𝔸 X] {σ : St 𝔸 S X} {w : W}

/-- A run of the pool that faults has a number of steps. -/
theorem PoolFaults.faultsIn (h : PoolFaults M σ w) : ∃ n, PoolFaultsIn M n σ w :=
  PoolFaults.proof_faultsIn h

theorem PoolFaultsIn.smul (hE : M.Equivariant) (π : FinPerm 𝔸) :
    ∀ (n : ℕ) {σ : St 𝔸 S X} {w : W}, PoolFaultsIn M n σ w → PoolFaultsIn M n (π • σ) (π • w) :=
  PoolFaultsIn.proof_smul hE π

/-- The first step of a run of the pool that faults may avoid any finite set of names. -/
theorem PoolFaultsIn.avoid (hE : M.Equivariant) {n : ℕ} (h : PoolFaultsIn M (n + 1) σ w)
    (F : Finset 𝔸) :
    ∃ B σ' w', PoolStep M σ w B σ' w' ∧ Disjoint B F ∧ PoolFaultsIn M n σ' w' :=
  PoolFaultsIn.proof_avoid hE h F

end Machine

namespace RAV

open Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]
  {X : Type} [Nominal 𝔸 X] {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} (R : Over M Mem)

/-! ## Faults -/

/-- A run of the SC pool from the erased memory that faults in `n` steps gives a run of the RA
pool that faults. -/
theorem rpoolFaults_of_faultsIn :
    ∀ (n : ℕ) (σ : St 𝔸 S X) (𝒱 : Views 𝔸) (m : Mem), PoolFaultsIn M n σ (R.erase m) →
      RPoolFaults R.MR (σ, 𝒱) m :=
  proof_rpoolFaults_of_faultsIn R

/-- **If a run of the SC pool from the erased memory faults, a run of the RA pool faults.** -/
theorem rpoolFaults_of_poolFaults {c : St 𝔸 S X × Views 𝔸} {m : Mem}
    (h : PoolFaults M c.1 (R.erase m)) : RPoolFaults R.MR c m :=
  proof_rpoolFaults_of_poolFaults R h

/-! ## Runs that exit -/

/-- A chain of steps of the RA pool to a configuration that is done is a run that exits. -/
theorem rpoolExits_of_chain {MR : Machine 𝔸 (S.withView 𝔸) Mem}
    {a a₁ : (St 𝔸 S X × Views 𝔸) × Mem} {B : Finset 𝔸}
    (h : Chain (fun a B a' => RPoolStep MR a.1 a.2 B a'.1 a'.2) a B a₁) {x : X}
    (hx : a₁.1.1.Done x) : RPoolExits MR a.1 a.2 B x a₁.2 :=
  proof_rpoolExits_of_chain h hx

/-- **If no run of the RA pool faults, a run of the SC pool from the erased memory that exits has
the outcome of the erasure of a run of the RA pool that exits.** -/
theorem rpoolExits_of_poolExits {c : St 𝔸 S X × Views 𝔸} {m : Mem}
    (hnf : ¬ RPoolFaults R.MR c m) {B : Finset 𝔸} {x : X} {w' : W}
    (h : PoolExits M c.1 (R.erase m) B x w') :
    ∃ B₁ x₁ m₁, RPoolExits R.MR c m B₁ x₁ m₁ ∧
      Res.mk B (x, w') = Res.mk B₁ (x₁, R.erase m₁) :=
  proof_rpoolExits_of_poolExits R hnf h

/-! ## Runs that diverge -/

/-- A run of the RA pool that diverges is a run of the SC pool from the erased memory that
diverges. -/
theorem RPoolDiverges.erase {c : St 𝔸 S X × Views 𝔸} {m : Mem} (h : RPoolDiverges R.MR c m) :
    PoolDiverges M c.1 (R.erase m) :=
  RPoolDiverges.proof_erase R h

/-- **If no run of the RA pool faults, a divergence of the SC scheduler from the erased memory is
a divergence of the RA pool.** -/
theorem rpoolDiverges_of_diverges {c : St 𝔸 S X × Views 𝔸} {m : Mem}
    (hnf : ¬ RPoolFaults R.MR c m) (h : M.withSched.Diverges (run c.1) (R.erase m)) :
    RPoolDiverges R.MR c m :=
  proof_rpoolDiverges_of_diverges R hnf h

@[simp] theorem Over.eraseRun_mk (B : Finset 𝔸) (x : X) (m : Mem) :
    R.eraseRun (Res.mk B (x, m)) = Res.mk B (x, R.erase m) :=
  Over.proof_eraseRun_mk R B x m

open Classical in
/-- **If no run of the RA pool faults, `out_RA`, erased, is `out` of the SC scheduler from the
erased memory.** -/
theorem outR_erase_of_not_faults {c : St 𝔸 S X × Views 𝔸} {m : Mem}
    (hnf : ¬ RPoolFaults R.MR c m) :
    (outR R.MR c m).map (fun O => Option.map R.eraseRun '' O) =
      M.withSched.out (run c.1) (R.erase m) :=
  proof_outR_erase_of_not_faults R hnf

open Classical in
/-- **(RA-R)**: the RA pool is the SC pool with one more fault.  With no hypothesis on the
configuration, `out_RA` is a fault, or erased it is `out` of the SC scheduler from the erased
memory. -/
theorem outR_fault_or (c : St 𝔸 S X × Views 𝔸) (m : Mem) :
    outR R.MR c m = none ∨
      (outR R.MR c m).map (fun O => Option.map R.eraseRun '' O) =
        M.withSched.out (run c.1) (R.erase m) := by
  by_cases hf : RPoolFaults R.MR c m
  · exact Or.inl (by unfold outR; rw [RA.ifp hf])
  · exact Or.inr (outR_erase_of_not_faults R hf)

open Classical in
/-- `out_RA` is a fault exactly if some run of the RA pool faults. -/
theorem outR_eq_none_iff {MR : Machine 𝔸 (S.withView 𝔸) Mem} {c : St 𝔸 S X × Views 𝔸} {m : Mem} :
    outR MR c m = none ↔ RPoolFaults MR c m :=
  proof_outR_eq_none_iff

end RAV

end SSA
