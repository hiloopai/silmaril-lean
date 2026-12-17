module

import Silmaril.SSA.KrishnaswamiDetRuns.Thread.Thms

/-!
# Using Neel Krishnaswami's inductive determinacy from a public import

An intermediate result can first belong to the post at a larger reservation.
The adapter below takes single-witness tails only at the reservation where
membership holds. On the standard heap the whole bind has a single witness.
-/

namespace SSA.DetRunsThreadClient

open Nom SepAlg
open scoped ProdAlg

universe u

section Machine

variable {N W F : Type u} [DecidableEq N] [Infinite N] {S : ActSig.{u}}
  [NomSepAlg N W] [Nominal N F] [∀ k, Nominal N (S.Arg k)] [∀ k, Nominal N (S.Ret k)]
  {M : Machine N S W} {sem : F → Set (Part N W F)} {X Z : Type u} [Nominal N X] [Nominal N Z]
  {D : Finset N} {k : Z → Tree (thrSigF N F S).R X} {Mid : Finset N → Set (Z × Part N W F)}

-- Mid need not be monotone. Return and part support pass to U, then
-- Krishnaswami's anti lemma brings determinacy back to L.
private theorem later
    (tail : ∀ L z r, D ⊆ L → Supports (↑L : Set N) (Tree.ret z : Tree (thrSigF N F S).R Z) →
      supp r ⊆ L → (z, r) ∈ Mid L → Pool.DetR M sem L (k z) r)
    (L : Finset N) (z : Z) (r : Part N W F) (dl : D ⊆ L)
    (hz : Supports (↑L : Set N) (Tree.ret z : Tree (thrSigF N F S).R Z)) (hr : supp r ⊆ L)
    (mem : ∃ U, L ⊆ U ∧ (z, r) ∈ Mid U) :
    V4b3f8f5b.SC.Pool.DetR M sem L (k z) r := by
  obtain ⟨U, lu, hu⟩ := mem
  exact (V4b3f8f5b.SC.Pool.DetR.of_single
    (tail U z r (dl.trans lu) (supports_mono lu hz) (hr.trans lu) hu)).anti lu

-- Older proofs of composite bounds can use the author's induction-based frame rule.
example {c : Tree (thrSigF N F S).R X} {p f pf : Part N W F}
    (w1 : NomSepAlg.W1 N W)
    (hs : ∀ (π : FinPerm N) (φ : F) (q : Part N W F), q ∈ sem φ → π • q ∈ sem (π • φ))
    (h : RunEffects.DetClosure.DetR M sem D c p) (j : Join p f pf) :
    RunEffects.DetClosure.DetR M sem D c pf :=
  V4b3f8f5b.SC.Pool.DetR.iff_closure.mp
    (V4b3f8f5b.SC.Pool.DetR.frame w1 hs (V4b3f8f5b.SC.Pool.DetR.iff_closure.mpr h) j)

end Machine

open Designated.Ref Designated.SC.Std

variable {N X Z : Type} [DecidableEq N] [Infinite N] [Nominal N X] [Nominal N Z]
  {D sd : Finset N} {p : Part N (Heap N) (thr N).Fml}

-- In particular, no supp p ⊆ D premise is needed to compose these proofs.
example {v : (thr N).Tr Z} {k : Z → (thr N).Tr X}
    {Mid : Finset N → Set (Z × Part N (Heap N) (thr N).Fml)}
    (hk : FunSupports (↑sd : Set N) k) (sub : sd ⊆ D)
    (hv : Pool.ValidRuns (model N).Mt (thr N).sem Mid (fun _ => ∅) D v p)
    (hd : V4b3f8f5b.SC.Pool.DetR (model N).Mt (thr N).sem D v p)
    (tail : ∀ L z r, D ⊆ L → Supports (↑L : Set N) (Tree.ret z : (thr N).Tr Z) →
      supp r ⊆ L → (z, r) ∈ Mid L → Pool.DetR (model N).Mt (thr N).sem L (k z) r)
    (ok : Pool.ValidRuns (model N).Mt (thr N).sem (fun _ => Set.univ) (fun _ => ∅)
      D (Tree.bind v k) p) :
    ∃ (s : Finset N) (b : Tree (model N).sig.R X),
      Supports (↑(D ∪ s) : Set N) b ∧ (model N).Mt.Det b {p.1} ∧
      Pool.LeRet (model N).Mt (thr N).sem (D ∪ s) (Tree.bind v k) b.thrF p :=
  V4b3f8f5b.SC.Pool.DetR.standard_iff.mp
    (V4b3f8f5b.SC.Pool.DetR.bind hk sub hv hd (later tail) ok)

-- Transfer an entire family of effect obligations without inspecting the tags.
example (P : Set Pred) (c : (thr N).Tr X) :
    (∀ t ∈ P, V4b3f8f5b.SC.Pool.UnitR (model N).Mt (thr N).sem t D c p) ↔
    (∀ t ∈ P, Pool.UnitR (model N).Mt (thr N).sem t D c p) := by
  exact ⟨fun h t ht => V4b3f8f5b.SC.Pool.UnitR.standard_iff.mp (h t ht),
    fun h t ht => V4b3f8f5b.SC.Pool.UnitR.standard_iff.mpr (h t ht)⟩

end SSA.DetRunsThreadClient
