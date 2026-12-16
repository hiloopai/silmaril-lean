module

public import Silmaril.SSA.Refinement.OpenLock.Correspondence.Thms
import Silmaril.Proofs.SSA.Refinement.OpenLock.Whole.Progress
import Silmaril.Proofs.SSA.Refinement.OpenLock.Whole.Cycle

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

theorem acquire_release (hW : NomSepAlg.W1 A W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm A) (φ : F) (x : Part A W F), x ∈ sem φ → π • x ∈ sem (π • φ))
    (full : Join a (cell W ℓ (LCell.full false R)) p)
    (left : NoFault.Domain M sem Sp s (acquireN ℓ (releaseN ℓ r)) p)
    (right : NoFault.Domain M sem Sp s r p) :
    NoFault.EquivS M sem Sp s (acquireN ℓ (releaseN ℓ r)) r p := by
  constructor
  · refine ⟨left, right, ?_⟩
    intro E _ B q t T o sub start token fit
    have ini : ARRel sem E t ℓ r p 2 (B, Cfg.one T t (acquireN ℓ (releaseN ℓ r)) p o, q)
        (B, Cfg.one T t r p o, q) := .start (Finset.Subset.refl _)
    refine ⟨PoolLe.of_isim ar_isim (fun _ _ _ h => h.same) ini, ?_⟩
    rintro _ rfl q' hs
    refine transfer hW hE hsem ar_isim ?_ ini fit (start.known (right.supports.mono sub)) hs
    intro i v w rel hf no
    cases rel with
    | done _ eq => exact eq
    | start =>
      obtain ⟨_, st⟩ := full_steps (M := M) (D := _) hf (FMap.val_single_self ..) full
      exact (no _ st).elim
    | mid _ tab held =>
      obtain ⟨_, hz⟩ := hf
      exact (no _ (EStep.mk hz (Step.release (FMap.val_single_self ..) (held.release tab))
        (Finset.disjoint_empty_left _))).elim
  · refine ⟨right, left, ?_⟩
    intro E _ B q t T o sub start token fit
    have a := start.known (left.supports.mono sub)
    have b := start.known (right.supports.mono sub)
    obtain ⟨_, st, st'⟩ := cycle (M := M) hW a (fits_one_iff.mp fit) full
    refine ⟨PoolLe.of_sreach hW hE hsem b a (Finset.Subset.refl B)
      ((Relation.ReflTransGen.single st).tail st'), ?_⟩
    rintro _ rfl q' h
    exact OpenLock.StuckAt.prepend h ((Relation.ReflTransGen.single (.inl st)).tail (.inl st'))

end SSA.Refinement.OpenLock.Whole.Proofs
