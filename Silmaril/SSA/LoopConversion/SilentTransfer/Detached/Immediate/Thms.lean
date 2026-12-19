module

public import Silmaril.SSA.LoopConversion.SilentTransfer.Detached.Immediate.Defs
public import Silmaril.SSA.LoopConversion.SilentTransfer.Detached.Thms
import Silmaril.Proofs.SSA.LoopConversion.SilentTransfer.Detached.Immediate

/-! Checking detached batches without enumerating interleavings.
See [Neel Krishnaswami's notice](../../../../../../NOTICES/KrishnaswamiSSA/README.md)
and [the guide](../../../../../../docs/ssa/ssa-v2/comparisons/loop-detached.md). -/

public section
namespace SSA.LoopConversion.SilentTransfer

open Pool Nom SepAlg Designated.SC.Std
open scoped ProdAlg

variable {A X Y : Type} [DecidableEq A] [Infinite A]

/-- Append another round when the parent returns. -/
theorem Immediate.bind {b : Option A} {c : (thr A).Tr X} {k : X → (thr A).Tr Y}
    (w : Immediate b c) (next : ∀ x, Immediate none (k x)) : Immediate b (Tree.bind c k) :=
  Proofs.Detached.bind w next

/-- When each fork is followed by a detach, any surviving workers
have no thread-table entry when the parent posts feedback. -/
theorem DetachedBatches.of_immediate [Nominal A X] [Nominal A Y]
    {s : Finset A} {P : Set (X × Part A (Heap A) (thr A).Fml)}
    {c : X → (thr A).Tr (Y ⊕ X)} (ok : ∀ x, Immediate none (c x)) : DetachedBatches s P c :=
  Proofs.Detached.immediate ok

end SSA.LoopConversion.SilentTransfer
