module

public import Silmaril.SSA.LoopConversion.SilentTransfer.Thms
public import Silmaril.SSA.Refinement.UniformSwap.RankAdvance.Thms

/-!
# Returned batches in the standard SC model

An independent sufficient test for case (c) of **Neel Krishnaswami**,
*ssa-v2*, `notes/concurrent/ghost.md` at `40205948d21147ae5b2b42aff969102051e0c930`.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section
namespace SSA.LoopConversion.SilentTransfer

open Nom SepAlg Pool Designated.SC.Std
open scoped ProdAlg

variable {A X Y : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y]

/-- For each admitted and named fitting start there are arbitrarily long
batches such that, if the root has a feedback result in the outbox,
the batch has no live threads. This does not require returning, drain
on a left exit, or an empty table, token map or observer. -/
def DrainedBatches (s : Finset A) (P : Set (X × Part A (Heap A) (thr A).Fml))
    (c : X → (thr A).Tr (Y ⊕ X)) : Prop :=
  ∀ (E : Pool.Env A (Heap A) (thr A).Fml (Y ⊕ X)) [MulAction (FinPerm A) E.Q]
    D T t x p o q, s ∪ supp x ⊆ D → (x, p) ∈ P → Start E D T t p o q →
    Fits (thr A).sem (Cfg.one T t (c x) p o) (E.part q) →
    ∀ n : ℕ, ∃ m ≥ n, ∀ V σ r y w,
      (sys (model A).Mt (thr A).sem E).Reach (D, Cfg.one T t (Tree.rounds c m x) p o, q) (V, σ, r) →
      σ.out.val t = some (Sum.inr y, w) → σ.pool.dom = ∅

end SSA.LoopConversion.SilentTransfer
