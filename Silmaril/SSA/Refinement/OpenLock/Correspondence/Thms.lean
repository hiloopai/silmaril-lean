module

public import Silmaril.SSA.Refinement.OpenLock.Thms
public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolStuckLaw.Thms
public import Silmaril.SSA.Refinement.NoFault.Validity.Thms
import Silmaril.Proofs.SSA.Refinement.OpenLock.Correspondence.Rival
import Silmaril.Proofs.SSA.Refinement.OpenLock.Correspondence.Tables
import Silmaril.Proofs.SSA.Refinement.OpenLock.Correspondence.Transfer
import Silmaril.Proofs.SSA.Refinement.OpenLock.Correspondence.Order

/-!
# Correspondence with Neel Krishnaswami's G4 proofs

Independent results relating `OpenLock` to *ssa-v2*, `lean/SSA/SC/Thread/PoolStuck.lean`
and `PoolStuckLaw.lean`, revision `e62cbca451533ba53a47f62ce5b214cf3ce59a7f`.
-/

public section

namespace SSA.Refinement.OpenLock.Correspondence

universe u

open Nom SepAlg Pool Observations
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {ℓ m t : A} {R : F} {p g g' : Part A W F}

/-- For a fixed environment the two definitions of stuck at an endpoint agree by reduction. -/
theorem stuckAt_iff {E : Pool.Env A W F X} {σ : Cfg A S W F X} {q q' : E.Q} :
    OpenLock.StuckAt M sem E D σ q q' ↔ Pool.StuckAt M sem E D σ q q' := Iff.rfl

variable {v w : Finset A × Cfg A S W F X × ULift.{u} Bool}

/-- The only difference at an enabled acquisition is the allowable mark. -/
theorem move_iff (b : Bool) :
    (sys M sem (contender X ℓ g g')).move v b w ↔
      b = false ∧ (sys M sem (Pool.Env.acq X ℓ g g')).move v b w :=
  Proofs.move_iff b

/-- Forgetting the mark gives exactly the same joint transition relation. -/
theorem tr_eq :
    (sys M sem (contender X ℓ g g')).tr = (sys M sem (Pool.Env.acq X ℓ g g')).tr :=
  Proofs.tr_eq

/-- Every finite endpoint test in the public family is invariant. -/
theorem at_iff (P : Test A S W F X) (σ : Cfg A S W F X) (q q' : ULift.{u} Bool) :
    At M sem P (contender X ℓ g g') D σ q q' ↔ At M sem P (Pool.Env.acq X ℓ g g') D σ q q' :=
  Proofs.at_iff P σ q q'

/-- Neither system admits infinitely many marked moves, even with arbitrary pool steps. -/
theorem no_inf :
    ¬ (sys M sem (Pool.Env.acq X ℓ g g')).Inf v ∧ ¬ (sys M sem (contender X ℓ g g')).Inf v :=
  Proofs.no_inf

/-- All five observations agree at every start and target. -/
theorem observations (σ τ : Cfg A S W F X) (q q' : ULift.{u} Bool) :
    let E := contender X ℓ g g'
    let U := Pool.Env.acq X ℓ g g'
    (Ends M sem E D σ q τ q' ↔ Ends M sem U D σ q τ q') ∧
    (Covers M sem E D σ q q' ↔ Covers M sem U D σ q q') ∧
    (DivAt M sem E D σ q q' ↔ DivAt M sem U D σ q q') ∧
    (Infs M sem E D σ q ↔ Infs M sem U D σ q) ∧
    (OpenLock.StuckAt M sem E D σ q q' ↔ Pool.StuckAt M sem U D σ q q') :=
  Proofs.observations σ τ q q'

omit [Infinite A] [Nominal A F] in
/-- Single-key resource. -/
theorem shares_one (H : Finset A) :
    shares W {ℓ} H R = cell W ℓ (halfCell (decide (ℓ ∈ H)) R) :=
  Proofs.shares_one H

/-- Held lock with no thread entries. -/
theorem table_one :
    table W {ℓ} {ℓ} R = heldTbl ℓ R :=
  Proofs.table_one

omit [Infinite A] [Nominal A F] in
/-- The uniform formula instance of the two-cell resource. -/
theorem shares_two (H : Finset A) :
    shares W {ℓ, m} H R =
      cell2 W ℓ (halfCell (decide (ℓ ∈ H)) R) m (halfCell (decide (m ∈ H)) R) :=
  Proofs.shares_two H

/-- The first lock is free, the second held. -/
theorem table_two (ne : ℓ ≠ m) :
    table W {ℓ, m} {m} R = tbl2 ℓ R m R :=
  Proofs.table_two ne

/-- The reversed order can deadlock *after* the original rival takes the lock. -/
theorem pair_at_acq (pr : Precise sem R) (ok : emp ∈ sem R) (ne : ℓ ≠ m)
    (r : Tree (thrSigF A F S).R X) :
    let pt := fun b b' => cell2 W ℓ (halfCell b R) m (halfCell b' R)
    let E := Pool.Env.acq X ℓ (pt false true) (pt true true)
    let σ := fun c => Cfg.one (tbl2 ℓ R m R) t c (pt false false) none
    Pool.StuckAt M sem E D (σ (pair ℓ m r)) ⟨false⟩ ⟨false⟩ ∧
    ¬ Pool.StuckAt M sem E D (σ (pair m ℓ r)) ⟨false⟩ ⟨false⟩ ∧
    Pool.StuckAt M sem E D (σ (pair m ℓ r)) ⟨false⟩ ⟨true⟩ :=
  Proofs.pair_at_acq pr ok ne r

variable [Nominal A X]
  {Sp : Finset A → Set (Part A W F)} {c d : Tree (thrSigF A F S).R X}

/-- For any domain the comparison consists of domain membership and the five clauses. -/
theorem on_iff {L : Set (Tree (thrSigF A F S).R X)} :
    NoFault.On M sem {dead} L Sp D c d p ↔
      c ∈ L ∧ d ∈ L ∧ ShowsLeS M sem Sp D c d p ∧ ShowsStuckS M sem Sp D c d p :=
  Proofs.on_iff

variable [∀ k, Nominal A (S.Arg k)]

/-- On the safety domain the extra test is exactly the original fifth clause. -/
theorem order_iff :
    Observations.Order M sem {dead} Sp D c d p ↔
      LeSRev M sem Sp D c d p ∧ ShowsStuckS M sem Sp D c d p :=
  Proofs.order_iff

/-- Krishnaswami's asymmetric counterexample excludes the comparison on the no-fault domain.
Only the first formula needs to admit the empty part. -/
theorem asymmetric_not_le {R' : F} (pr : Precise sem R) (pr' : Precise sem R')
    (ok : emp ∈ sem R) (ne : ℓ ≠ m) (r : Tree (thrSigF A F S).R X) :
    ¬ NoFault.LeS M sem (fun _ => ∅) D (pair ℓ m r) (pair m ℓ r)
      (cell2 W ℓ (halfCell false R) m (halfCell false R')) :=
  fun h => not_showsStuckS_acquire_acquire pr pr' ok ne r D (on_iff.mp h).2.2.2

end SSA.Refinement.OpenLock.Correspondence
