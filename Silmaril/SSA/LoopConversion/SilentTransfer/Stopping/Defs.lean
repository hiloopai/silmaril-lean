module

public import Silmaril.SSA.LoopConversion.SilentTransfer.Detached.Defs

/-! Workers ending in stop in Neel Krishnaswami's standard SSA-v2 pool.
These sufficient tests for case (c) are independent Silmaril definitions.
See [the notice](../../../../../NOTICES/KrishnaswamiSSA/README.md). -/

@[expose] public section
namespace SSA.LoopConversion.SilentTransfer

open Pool Nom SepAlg Designated.SC.Std
open scoped ProdAlg

variable {A X Y : Type} [DecidableEq A] [Infinite A]

/-- Live workers have only a well-founded tree of base operations to stop.
The thread table is unrestricted. -/
def StoppingWorkers (σ : Cfg A (model A).sig (Heap A) (thr A).Fml Y) : Prop :=
  ∀ a c p, σ.pool.val a = some (c, p) → BaseToStop c

variable [Nominal A X] [Nominal A Y]

/-- As in DrainedBatches, the lengths can depend on the start. Only a
posted right return restricts the original batch. Observer peers are free. -/
def StoppingBatches (s : Finset A) (P : Set (X × Part A (Heap A) (thr A).Fml))
    (c : X → (thr A).Tr (Y ⊕ X)) : Prop :=
  ∀ (E : Pool.Env A (Heap A) (thr A).Fml (Y ⊕ X)) [MulAction (FinPerm A) E.Q]
    D T t x p o q, s ∪ supp x ⊆ D → (x, p) ∈ P → Start E D T t p o q →
    Fits (thr A).sem (Cfg.one T t (c x) p o) (E.part q) →
    ∀ n : ℕ, ∃ m ≥ n, ∀ V σ r y w,
      (sys (model A).Mt (thr A).sem E).Reach (D, Cfg.one T t (Tree.rounds c m x) p o, q) (V, σ, r) →
      σ.out.val t = some (Sum.inr y, w) → StoppingWorkers σ

end SSA.LoopConversion.SilentTransfer
