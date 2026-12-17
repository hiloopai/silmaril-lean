module

public import Silmaril.SSA.Refinement.ClosedOverPlus.Defs
public import Silmaril.SSA.KrishnaswamiPoolContexts.Thread.PoolAdequacyR.Thms
public import Silmaril.SSA.Refinement.ClosedOver.Safety
import Silmaril.Proofs.SSA.Refinement.ClosedOverPlus.Order

/-!
# Initialized RA adequacy for Neel Krishnaswami's SC order on runs

New proofs for *ssa-v2*, concurrent refinement §§4.7, 4.14.
No equation law table is assumed. I0 enters only at comparison of different programs.
-/

public section

namespace SSA.Refinement.ClosedOverPlus

open Nom SepAlg Pool RAV
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {W Mem X : Type} [NomSepAlg A W] [NomSepAlg A Mem] [Nominal A X]
  {M : Machine A S W}

section Pool

variable (R : Over M Mem) {c : St A S X × Views A} {m : Mem}

/-- The raw deadlock-sensitive observation has exactly the original fault test. -/
theorem outRPlus_eq_none_iff {MR : Machine A (S.withView A) Mem} :
    outRPlus MR c m = none ↔ RPoolFaults MR c m := by
  simp only [outRPlus, Option.map_eq_none_iff, outR_eq_none_iff]

/-- In the nonfaulting set, the deadlock tag witnesses a reachable stuck pool. -/
theorem deadlock_mem_iff {MR : Machine A (S.withView A) Mem}
    {O : Set (Option (Option (Res A (X × Mem))))} (ho : outRPlus MR c m = some O) :
    none ∈ O ↔ RPoolDeadlocks9BA MR c m := by
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp ho
  simp [withDeadlock]

/-- Erasure cannot mask an RA fault as a nonfaulting outcome set. -/
theorem erased_eq_none_iff : erased R c m = none ↔ RPoolFaults R.MR c m := by
  simp only [erased, Option.map_eq_none_iff, outRPlus_eq_none_iff]

/-- (RA-S⁺) At any fault-free pool, possible deadlock, divergence and bound
results agree with SC. No hypothesis about empty action sets is needed. -/
theorem erase_of_not_faults (hf : ¬ RPoolFaults R.MR c m) :
    erased R c m = M.withSched.outPlus (run c.1) (R.erase m) :=
  Proofs.erase_of_not_faults R hf

/-- Exact boundary at any pool. Equality allows faults on both sides, since
a possible fault masks even the deadlocks. The only mismatch is an extra RA fault. -/
theorem erase_iff :
    erased R c m = M.withSched.outPlus (run c.1) (R.erase m) ↔
      (RPoolFaults R.MR c m → M.withSched.Faults (run c.1) (R.erase m)) :=
  Proofs.erase_iff R

end Pool

variable {R : Over M Mem} {F : Type} [Nominal A F] {sem : F → Set (Part A W F)}
  {s : Finset A} {c d : Tree (thrSigF A F S).R X} {h : W} {V : RA.View A} {m : Mem}

/-- (RA-S⁺) Local SC validity on runs discharges the reachable-fault condition
for the main thread. The input view need only be current on its owned part. -/
theorem of_validRuns {Post : Finset A → Set (X × Part A W F)}
    (hv : ValidRuns M sem Post (fun _ => ∅) s c (h, emp)) (hc : R.CurAt V h m) :
    closed R c V m = M.withSched.outPlus (run (St.init (Tree.forget c))) (R.erase m) :=
  erase_of_not_faults R (ClosedOver.not_faults hv hc)

/-- (P6⁺) Both pools exclude faults and every erased observation of the lower
program occurs above. The run order supplies both validity proofs. -/
theorem le (h0 : ∀ a w, M.step a w ≠ some ∅)
    (hl : LeRet M sem s c d (h, emp)) (hc : R.CurAt V h m) :
    OutLe (closed R c V m) (closed R d V m) :=
  Proofs.le h0 hl hc

/-- Mutual run order gives equality at every admissible start, with no support
bound on the idle frame and no additional nodewise safety premise. -/
theorem equiv (h0 : ∀ a w, M.step a w ≠ some ∅)
    (he : EquivRet M sem s c d (h, emp)) (hc : R.CurAt V h m) :
    closed R c V m = closed R d V m :=
  Proofs.equiv h0 he hc

end SSA.Refinement.ClosedOverPlus
