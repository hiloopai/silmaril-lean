module

public import Silmaril.SSA.KrishnaswamiDec16.RA.PoolAdequacy.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Compatibility.Total

/-! New Silmaril proofs for Neel Krishnaswami’s history scheduler.
See `docs/ssa/guides/ssa-krishnaswami-dec16.md`. -/

public section

namespace SSA.RAV

open Nom SepAlg Pool Machine
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]
  {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {X : Type} [Nominal 𝔸 X]

variable (R : Over M Mem) {c : St 𝔸 S X × Views 𝔸} {m : Mem}

/-- A stuck erased pool is stuck on histories unless the current configuration faults. -/
theorem RPoolStuck.of_erase (hnf : ¬ RPoolFault R.MR c m) (h : PoolStuck M c.1 (R.erase m)) :
    RPoolStuck R.MR c m :=
  Dec16Proofs.stuck_of_erase R hnf h

/-- Lift finite reachability at a fault-free configuration. The permutation at the
destination accounts for new names that were already present in a history or a view. -/
theorem RPoolReaches.of_erase {τ : St 𝔸 S X} {y : W}
    (hnf : ¬ RPoolFaults R.MR c m) (hr : PoolReaches M c.1 (R.erase m) τ y) :
    ∃ (π : FinPerm 𝔸) (𝒱 : Views 𝔸) (m' : Mem),
      RPoolReaches R.MR c m (π • τ, 𝒱) m' ∧ R.erase m' = π • y ∧
        ¬ RPoolFaults R.MR (π • τ, 𝒱) m' := by
  have hl := Dec16Proofs.liftPath R hr 1 c.2 m
  rw [one_smul, one_smul] at hl
  exact hl rfl hnf

/-- Deadlock is observable separately from divergence, even though the outcome
comparison `outR_erase_of_not_faults` does not record deadlock. -/
theorem rpoolDeadlocks_iff_blocked (hnf : ¬ RPoolFaults R.MR c m) :
    RPoolDeadlocks R.MR c m ↔ M.withSched.Blocked (run c.1) (R.erase m) :=
  ⟨fun h => h.blocked R, Dec16Proofs.deadlocks_of_blocked R hnf⟩

variable {R} {σ : St 𝔸 S X} {P : Set W} {Q : Set (X × W)}

/-- Lift each framed SC state to a current history memory to reflect totality. -/
theorem Over.PoolTripleTotal.tripleTotal (ht : R.PoolTripleTotal σ P Q) :
    M.withSched.TripleTotal (run σ) P Q :=
  Dec16Proofs.tripleTotal ht

/-- An SC total triple and absence of RA faults at every admissible start
are together necessary and sufficient. Currency concerns the owned part. -/
theorem Over.poolTripleTotal_iff :
    R.PoolTripleTotal σ P Q ↔ M.withSched.TripleTotal (run σ) P Q ∧
      ∀ h ∈ P, ∀ V m, R.CurAt V h m → ¬ RPoolFaults R.MR (σ, Views.init V) m :=
  ⟨fun ht => ⟨ht.tripleTotal, fun h hh V m hc => (ht.1 h hh V m hc).1⟩,
    fun h => Over.poolTripleTotal_of_tripleTotal h.2 h.1⟩

/-- Return safety at every input discharges the extra condition for a closed tree. -/
theorem safeRet_poolTripleTotal_iff {Fml : Type} [Nominal 𝔸 Fml] [Nonempty Fml]
    {sem : Fml → Set (Part 𝔸 W Fml)} {t : Tree (thrSigF 𝔸 Fml S).R X}
    (hs : ∀ h ∈ P, ∃ D, supp h ⊆ D ∧ SafeRetRev M sem D t ((h, emp) : Part 𝔸 W Fml)) :
    R.PoolTripleTotal (St.init (Tree.forget t)) P Q ↔
      M.withSched.TripleTotal (run (St.init (Tree.forget t))) P Q :=
  ⟨Over.PoolTripleTotal.tripleTotal, safeRet_poolTripleTotal hs⟩

end SSA.RAV
