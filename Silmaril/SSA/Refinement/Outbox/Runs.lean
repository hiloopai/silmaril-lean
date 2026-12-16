module

public import Silmaril.SSA.Refinement.Outbox.Defs

/-! New Silmaril proof for Neel Krishnaswami's *ssa-v2*, concurrent
refinement §4.11, H3. See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section

universe u

namespace SSA.Refinement.Outbox

open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]

/-- The frame clause of `SafeDFRev.base`, without a continuation.
As in the scheduler, a private name must avoid the known names. -/
def Local (M : Machine A S W) (K : Finset A) (σ : Pool.Cfg A S W F X) : Prop :=
  ∀ i (k : S.Kind) (v : S.Arg k) κ p, σ.pool.val i = some (Tree.node ⟨.inl k, v⟩ κ, p) →
    ∀ g w, Join p.1 g w → M.step ⟨k, v⟩ w ≠ none ∧
      ∀ B b w', M.ActStep ⟨k, v⟩ w B b w' → Disjoint B K → ∃ h', Join h' g w'

/-- Stop history at its source. Both variants of a pool stop require this
live node. The part must still meet the stop post at any later knowledge. -/
def StopBound (Sp : Finset A → Set (Part A W F)) (t : A) (K : Finset A)
    (σ : Pool.Cfg A S W F X) : Prop :=
  ∀ κ r, σ.pool.val t = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, r) →
    ∀ K', K ⊆ K' → r ∈ Sp K'

/-- Sufficient run conditions for (R). The stop bound is imposed even
before a stop has fired, so no event is inferred from a terminal table. -/
structure Valid (M : Machine A S W) (sem : F → Set (Part A W F))
    (Post : Finset A → Set (X × Part A W F)) (Sp : Finset A → Set (Part A W F))
    (s : Finset A) (c : Tree (thrSigF A F S).R X) (p : Part A W F) : Prop where
  supports : Supports (↑s : Set A) c
  returns : Returns M sem Post Sp s c p
  prefixes : ∀ (E : Pool.Env A W F X) [MulAction (FinPerm A) E.Q] D q t T o,
    s ⊆ D → Start E D T t p o q → StopOk sem Sp o → Fits sem (Cfg.one T t c p o) (E.part q) →
    ∀ K σ q', (sys M sem E).Reach (D, Cfg.one T t c p o, q) (K, σ, q') →
    ¬ Fault M sem σ (E.part q') ∧ Local M K σ ∧ StopBound Sp t K σ

end SSA.Refinement.Outbox
