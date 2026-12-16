module

public import Silmaril.SSA.Refinement.OpenLock.Correspondence.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawAcquire.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawRelease.Thms
import Silmaril.Proofs.SSA.Refinement.OpenLock.Whole.Progress

/-! The acquire and release in Krishnaswami's round-trip simulation are enabled at a full share. -/

public section

namespace SSA.Refinement.OpenLock.Whole.Proofs

universe u

open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {ℓ m t : A} {R R' : F} {p a b : Part A W F}
  {E : Pool.Env A W F X} {q : E.Q}
  {c d r : Tree (thrSigF A F S).R X} {σ : Cfg A S W F X}

variable [∀ k, Nominal A (S.Arg k)] [Nominal A X]
  {Sp : Finset A → Set (Part A W F)} {s : Finset A}

theorem release_shows (hW : NomSepAlg.W1 A W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm A) (φ : F) (x : Part A W F), x ∈ sem φ → π • x ∈ sem (π • φ))
    (full : Join a (cell W ℓ (LCell.full false R)) p)
    (left : M.SafeDRev sem (fun _ => Set.univ) Sp s (acquireN ℓ (releaseN ℓ r)) p)
    (right : M.SafeDRev sem (fun _ => Set.univ) Sp s r p) :
    ShowsStuckS M sem Sp s (acquireN ℓ (releaseN ℓ r)) r p := by
  intro E _ B q t T o sub start token fit q' hs
  refine transfer hW hE hsem (ar_isim (t := t) (ℓ := ℓ) (r := r) (p := p)) ?_
    (.start (Finset.Subset.refl _)) (good_one_of_safeDRev left sub token fit)
    (start.known (right.supports.mono sub)) hs
  intro i v w rel hg no
  cases rel with
  | done _ eq => exact eq
  | start =>
    obtain ⟨_, st⟩ := full_steps hg (FMap.val_single_self ..) full
    exact (no _ st).elim
  | mid _ tab _ =>
    obtain ⟨_, hf⟩ := hg.fits
    obtain ⟨_, _, st⟩ := can_releaseRev hf (FMap.val_single_self ..)
      (hg.safe t _ _ (FMap.val_single_self ..)) tab
    exact (no _ (EStep.mk hf st (Finset.disjoint_empty_left _))).elim

end SSA.Refinement.OpenLock.Whole.Proofs
