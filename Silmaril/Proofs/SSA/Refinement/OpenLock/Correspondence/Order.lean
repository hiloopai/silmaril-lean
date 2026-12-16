module

public import Silmaril.SSA.Refinement.OpenLock.Thms
public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolStuckLaw.Thms
public import Silmaril.SSA.Refinement.NoFault.Validity.Thms

/-! Identify the public endpoint test with Krishnaswami's fifth clause on either domain. -/

public section

namespace SSA.Refinement.OpenLock.Correspondence.Proofs

universe u

open Nom SepAlg Pool Observations
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {ℓ m t : A} {R : F} {p g g' : Part A W F}

variable [Nominal A X]
  {Sp : Finset A → Set (Part A W F)} {c d : Tree (thrSigF A F S).R X}

theorem on_iff {L : Set (Tree (thrSigF A F S).R X)} :
    NoFault.On M sem {dead} L Sp D c d p ↔
      c ∈ L ∧ d ∈ L ∧ ShowsLeS M sem Sp D c d p ∧ ShowsStuckS M sem Sp D c d p := by
  constructor
  · intro h
    refine ⟨h.left, h.right, h.shows, ?_⟩
    exact fun E _ B q t T o sub start token fit =>
      (h.pool E B q t T o sub start token fit).extra dead rfl
  · rintro ⟨hc, hd, old, stuck⟩
    refine ⟨hc, hd, fun E _ B q t T o sub start token fit =>
      ⟨showsLeS_iff.mp old E B q t T o sub start token fit, ?_⟩⟩
    rintro _ rfl
    exact stuck E B q t T o sub start token fit

variable [∀ k, Nominal A (S.Arg k)]

theorem order_iff :
    Observations.Order M sem {dead} Sp D c d p ↔
      LeSRev M sem Sp D c d p ∧ ShowsStuckS M sem Sp D c d p := by
  rw [← NoFault.on_safe_iff, on_iff]
  exact ⟨fun ⟨hc, hd, old, stuck⟩ => ⟨⟨hc, hd, old⟩, stuck⟩,
    fun ⟨h, stuck⟩ => ⟨h.safe, h.safe', h.shows, stuck⟩⟩

end SSA.Refinement.OpenLock.Correspondence.Proofs
