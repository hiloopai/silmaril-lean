module

public import Silmaril.SSA.Refinement.OpenLock.Defs
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridge.Thms
import Silmaril.Proofs.SSA.Refinement.OpenLock.Fit
import Silmaril.Proofs.SSA.Refinement.OpenLock.Names
import Silmaril.Proofs.SSA.Refinement.OpenLock.Wait
import Silmaril.Proofs.SSA.Refinement.OpenLock.Pair
import Silmaril.Proofs.SSA.Refinement.OpenLock.Single
import Silmaril.Proofs.SSA.Refinement.OpenLock.Order
import Silmaril.Proofs.SSA.Refinement.OpenLock.Safe

/-!
# Half shares separate open pools

Independent proofs of G4 in Neel Krishnaswami's *ssa-v2*, `notes/concurrent/refinement.md`
§§4.1, 4.3, 4.9 at `a2ebf544f396e3308a97fe978015623e04822480`.
For the typed standard-model witnesses import `Silmaril.SSA.Refinement.OpenLock.Standard.Thms`.
-/

public section

namespace SSA.Refinement.OpenLock

universe u
open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} {K H D : Finset A} {R : F} {ℓ m t : A} {sem : F → Set (Part A W F)}

/-- The two complementary halves and the empty ancillary slots fit the table. -/
theorem fits (pr : Precise sem R) (free : ∀ k ∈ K, k ∉ H → emp ∈ sem R)
    (t : A) (c : Tree (thrSigF A F S).R X) :
    Fits sem (Cfg.one (table W K H R) t c (shares W K ∅ R) none) (shares W K H R) :=
  Proofs.fits pr free t c

section Named

variable [Nominal A X]

/-- An acquisition is a legal named offer if its key and both parts are supported. -/
theorem contender_named {g g' : Part A W F} (hg : supp g ⊆ D) (hg' : supp g' ⊆ D)
    (hl : ℓ ∈ D) : (contender X ℓ g g').Named D :=
  Proofs.contender_named hg hg' hl

/-- Named start for the two-lock test. -/
theorem rival_start (ht : t ∈ D) (sub : {ℓ, m} ⊆ D) (hR : supp R ⊆ D) :
    Start (rival W X ℓ m R) D (table W {ℓ, m} {m} R) t (shares W {ℓ, m} ∅ R) none ⟨false⟩ :=
  Proofs.rival_start ht sub hR

/-- Named start for the single-lock test. -/
theorem holder_start (ht : t ∈ D) (sub : {ℓ} ⊆ D) (hR : supp R ⊆ D) :
    Start (holder W X ℓ R) D (table W {ℓ} {ℓ} R) t (shares W {ℓ} ∅ R) none PUnit.unit :=
  Proofs.holder_start ht sub hR

end Named

variable [∀ k, Nominal A (S.Ret k)] {M : Machine A S W} {r : Tree (thrSigF A F S).R X}

/-- A prefix in the joint transition system preserves possible deadlock at the same endpoint. -/
theorem StuckAt.prepend {E : Pool.Env A W F X} {σ σ' : Cfg A S W F X}
    {q q' q'' : E.Q} {D' : Finset A}
    (h : StuckAt M sem E D' σ' q' q'') (path : (sys M sem E).Reach (D, σ, q) (D', σ', q')) :
    StuckAt M sem E D σ q q'' := by
  obtain ⟨d, τ, hr, dead⟩ := h
  exact ⟨d, τ, path.trans hr, dead⟩

/-- A singleton waiting for a held lock is stuck here if all environment moves are refused. -/
theorem stuck_here {T : Tbl A W F} {p : Part A W F} {E : Pool.Env A W F X} {q : E.Q}
    (held : T.lk.val ℓ = some (R, .held))
    (noMove : ∀ mark v, ¬ (sys M sem E).move (D, Cfg.one T t (acquireN ℓ r) p none, q) mark v) :
    StuckAt M sem E D (Cfg.one T t (acquireN ℓ r) p none) q q :=
  Proofs.stuck_here held noMove

/-- Only the first order can be stuck at the initial endpoint. The reverse
order can be stuck at the final endpoint. Neither run evaluates the continuation. -/
theorem pair_test (pr : Precise sem R) (ok : emp ∈ sem R) (ne : ℓ ≠ m) :
    let E := rival W X ℓ m R
    let σ := startCfg W {ℓ, m} {m} R t
    StuckAt M sem E D (σ (pair ℓ m r)) ⟨false⟩ ⟨false⟩ ∧
    ¬ StuckAt M sem E D (σ (pair m ℓ r)) ⟨false⟩ ⟨false⟩ ∧
    StuckAt M sem E D (σ (pair m ℓ r)) ⟨false⟩ ⟨true⟩ :=
  Proofs.pair_test pr ok ne

/-- At a lock held by a stationary partner, acquire is stuck immediately.
Return can finish and is never stuck. The protected invariant need not contain emp. -/
theorem single_test (pr : Precise sem R) (x : X) :
    let E := holder W X ℓ R
    let σ := startCfg W {ℓ} {ℓ} R t
    StuckAt M sem E D (σ (acquireN ℓ r)) .unit .unit ∧
    Ends M sem E D (σ (Tree.ret x)) .unit
      (Cfg.oneRet (table W {ℓ} {ℓ} R) t x (shares W {ℓ} ∅ R) none) .unit ∧
    ¬ StuckAt M sem E D (σ (Tree.ret x)) .unit .unit :=
  Proofs.single_test pr x

variable [∀ k, Nominal A (S.Arg k)] [Nominal A X]
  {x : X} {Sp : Finset A → Set (Part A W F)}

open Observations

/-- The fifth observation refutes this direction for every initial knowledge set. -/
theorem pair_not_le (pr : Precise sem R) (ok : emp ∈ sem R) (ne : ℓ ≠ m) :
    ¬ Order M sem {dead} (fun _ => ∅) D (pair ℓ m r) (pair m ℓ r) (shares W {ℓ, m} ∅ R) :=
  Proofs.pair_not_le pr ok ne

/-- Exchange the keys, keeping the *same* local resource, to refute the other direction. -/
theorem pair_incomparable (pr : Precise sem R) (ok : emp ∈ sem R) (ne : ℓ ≠ m) :
    let p := shares W {ℓ, m} ∅ R
    ¬ Order M sem {dead} (fun _ => ∅) D (pair ℓ m r) (pair m ℓ r) p ∧
    ¬ Order M sem {dead} (fun _ => ∅) D (pair m ℓ r) (pair ℓ m r) p := by
  refine ⟨pair_not_le pr ok ne, ?_⟩
  rw [Finset.pair_comm ℓ m]
  exact pair_not_le pr ok ne.symm

/-- No acquire at this half share refines a bare return in the five-clause order. -/
theorem single_not_le (pr : Precise sem R) (x : X) :
    ¬ Order M sem {dead} (fun _ => ∅) D (acquireN ℓ r) (Tree.ret x) (shares W {ℓ} ∅ R) :=
  Proofs.single_not_le pr x

/-- With return as continuation both sides are safe and equivalent in the four-clause order. -/
theorem pair_old (hl : ℓ ∈ D) (hm : m ∈ D) (hx : supp x ⊆ D)
    (ne : ℓ ≠ m) :
    EquivSRev M sem Sp D (pair ℓ m (Tree.ret x)) (pair m ℓ (Tree.ret x)) (shares W {ℓ, m} ∅ R) :=
  Proofs.pair_old hl hm hx ne

/-- With a release and return the old one-way comparison holds at the very same half. -/
theorem single_old (pr : Precise sem R) (hl : ℓ ∈ D) (hx : supp x ⊆ D) :
    LeSRev M sem Sp D (acquireN ℓ (releaseN ℓ (Tree.ret x))) (Tree.ret x) (shares W {ℓ} ∅ R) :=
  Proofs.single_old pr hl hx

end SSA.Refinement.OpenLock
