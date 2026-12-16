module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Forward.Thms
public import Silmaril.SSA.KrishnaswamiDec16.RA.SchedNom.Thms
public import Silmaril.SSA.KrishnaswamiDec16.RA.Out.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolAdequacy.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.RA.Closed

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Closed.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# A safe closed program has no race ((RA-K), (RA-S); notes/concurrent/ra/sc.md S3)

* `RInv.not_faults`: **(RA-K) for a pool.**  From a configuration of the RA pool that is related to
  a pool with its parts, no run of the RA pool faults, if no run of the SC pool faults from the
  erased memory.  The runs of the RA pool keep the invariant (`RInv.forward`), after a renaming
  of the names of each step away from the names known, and a related configuration has no
  race (`RInv.not_fault`).
* `RInv.outR_erase`: **(RA-S) for a pool.**  So `out_RA`, erased, is `out` of the SC scheduler from
  the erased memory.
* `safeRet_not_rfaults`: **(RA-K) for a closed program.**  A tree that is safe with the part
  `(h, ∅)`, and does not stop its thread, has no run of the RA pool that faults, from a memory `m`
  and a view that is current for the part of `m` over `h`.  The SC half is (K5),
  `Pool.safeD_not_faults`.
* `safeRet_outR_erase`: **(RA-S) for a closed program.**
* `safeRet_not_rfaults_cur`, `safeRet_outR_erase_cur`: the same from a view that is current for all
  the memory, as the lift of an SC state with its view is.

The hypotheses on the SC machine ((W1), equivariance) are not asked: an `Over` makes them true
(`Over.sc_w1`, `Over.sc_equivariant`).
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped ProdAlg

namespace RAV

open Pool Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]
  {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {Fml : Type} [Nominal 𝔸 Fml] {X : Type}
  [Nominal 𝔸 X] {R : Over M Mem} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}

/-- From a related configuration no run of the RA pool of `n` steps faults, if no run of the SC
pool faults from the erased memory. -/
theorem RInv.not_faultsIn :
    ∀ (n : ℕ) (D : Finset 𝔸) (c : St 𝔸 S X × Views 𝔸) (m : Mem) (σ : Cfg 𝔸 S W Fml X),
      RInv R sem t₀ g D c m σ → ¬ M.PoolFaults c.1 (R.erase m) → ¬ RPoolFaultsIn R.MR n c m :=
  RInv.proof_not_faultsIn

/-- **(RA-K) for a pool.**  From a related configuration no run of the RA pool faults, if no run of
the SC pool faults from the erased memory: no run has a race. -/
theorem RInv.not_faults {c : St 𝔸 S X × Views 𝔸} {m : Mem} (hI : RInv R sem t₀ g D c m σ)
    (hsc : ¬ M.PoolFaults c.1 (R.erase m)) : ¬ RPoolFaults R.MR c m :=
  RInv.proof_not_faults hI hsc

/-- **(RA-S) for a pool.**  From a related configuration, if no run of the SC pool faults from the
erased memory, `out_RA`, erased, is `out` of the SC scheduler from the erased memory. -/
theorem RInv.outR_erase {c : St 𝔸 S X × Views 𝔸} {m : Mem} (hI : RInv R sem t₀ g D c m σ)
    (hsc : ¬ M.PoolFaults c.1 (R.erase m)) :
    (outR R.MR c m).map (fun O => Option.map R.eraseRun '' O) =
      M.withSched.out (run c.1) (R.erase m) :=
  outR_erase_of_not_faults R (hI.not_faults hsc)

variable [Nonempty Fml] {c : Tree (thrSigF 𝔸 Fml S).R X} {h : W} {m : Mem} {V : RA.View 𝔸}

/-- **(RA-K) for a closed program.**  A tree that is safe with the part `(h, ∅)`, and does not stop
its thread, has no run of the RA pool that faults, from a memory `m` at a view that is current
for the part of `m` over `h`: no run faults as a run of the SC pool does, and none has a
race. -/
theorem safeRet_not_rfaults (hs : SafeRetRev M sem D c ((h, emp) : Part 𝔸 W Fml))
    (hh : supp h ⊆ D) (hcur : R.CurAt V h m) :
    ¬ RPoolFaults R.MR (St.init (Tree.forget c), Views.init V) m :=
  proof_safeRet_not_rfaults hs hh hcur

/-- **(RA-S) for a closed program.**  For such a tree `out_RA`, erased, is `out` of the SC
scheduler from the erased memory. -/
theorem safeRet_outR_erase (hs : SafeRetRev M sem D c ((h, emp) : Part 𝔸 W Fml))
    (hh : supp h ⊆ D) (hcur : R.CurAt V h m) :
    (outR R.MR (St.init (Tree.forget c), Views.init V) m).map
        (fun O => Option.map R.eraseRun '' O) =
      M.withSched.out (run (St.init (Tree.forget c))) (R.erase m) :=
  outR_erase_of_not_faults R (safeRet_not_rfaults hs hh hcur)

/-- (RA-K) for a closed program, from a view that is current for all the memory. -/
theorem safeRet_not_rfaults_cur {g₀ : W} (hs : SafeRetRev M sem D c ((h, emp) : Part 𝔸 W Fml))
    (hh : supp h ⊆ D) (hV : R.Cur V m) (hj : Join h g₀ (R.erase m)) :
    ¬ RPoolFaults R.MR (St.init (Tree.forget c), Views.init V) m :=
  safeRet_not_rfaults hs hh (R.curAt_of_whole hV (Sub.of_join_left hj))

/-- (RA-S) for a closed program, from a view that is current for all the memory. -/
theorem safeRet_outR_erase_cur {g₀ : W} (hs : SafeRetRev M sem D c ((h, emp) : Part 𝔸 W Fml))
    (hh : supp h ⊆ D) (hV : R.Cur V m) (hj : Join h g₀ (R.erase m)) :
    (outR R.MR (St.init (Tree.forget c), Views.init V) m).map
        (fun O => Option.map R.eraseRun '' O) =
      M.withSched.out (run (St.init (Tree.forget c))) (R.erase m) :=
  safeRet_outR_erase hs hh (R.curAt_of_whole hV (Sub.of_join_left hj))

end RAV

end SSA
