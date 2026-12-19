module

public import Silmaril.SSA.LoopConversion.SilentTransfer.Stopping.Forks.Defs
public import Silmaril.SSA.LoopConversion.SilentTransfer.Stopping.Thms
import Silmaril.Proofs.SSA.LoopConversion.SilentTransfer.Stopping.Forks

/-! Check the children of each original round in Neel Krishnaswami's
SSA-v2 model. See [the notice](../../../../../../NOTICES/KrishnaswamiSSA/README.md)
and [the guide](../../../../../../docs/ssa/ssa-v2/comparisons/loop-stopping.md). -/

public section
namespace SSA.LoopConversion.SilentTransfer

open Pool Nom SepAlg Designated.SC.Std
open scoped ProdAlg

variable {A X Y : Type} [DecidableEq A] [Infinite A]

theorem StoppingForks.ret (x : X) : StoppingForks (Tree.ret x : (thr A).Tr X) :=
  Proofs.Stopping.ret x

theorem StoppingForks.node {α : (thrSigF A (thr A).Fml (model A).sig).Act}
    {κ : (thrSigF A (thr A).Fml (model A).sig).R α → (thr A).Tr X}
    (ne : α.kind ≠ .inr .fork) (next : ∀ r, StoppingForks (κ r)) :
    StoppingForks (Tree.node α κ) :=
  Proofs.Stopping.node ne next

theorem StoppingForks.fork {P Q : (thr A).Fml}
    {κ : (thrSigF A (thr A).Fml (model A).sig).R ⟨.inr .fork, (P, Q)⟩ → (thr A).Tr X}
    (child : BaseToStop (κ (.inr .unit))) (parent : ∀ a, StoppingForks (κ (.inl a))) :
    StoppingForks (Tree.node ⟨.inr .fork, (P, Q)⟩ κ) :=
  Proofs.Stopping.fork child parent

theorem StoppingForks.bind {c : (thr A).Tr X} {k : X → (thr A).Tr Y}
    (w : StoppingForks c) (next : ∀ x, StoppingForks (k x)) : StoppingForks (Tree.bind c k) :=
  Proofs.Stopping.bind w next

/-- The parent is unrestricted between forks. This criterion works for every
batch length and interleaving, with or without a handle at feedback. -/
theorem StoppingBatches.of_forks [Nominal A X] [Nominal A Y]
    {s : Finset A} {P : Set (X × Part A (Heap A) (thr A).Fml)}
    {c : X → (thr A).Tr (Y ⊕ X)} (ok : ∀ x, StoppingForks (c x)) : StoppingBatches s P c :=
  Proofs.Stopping.batches ok

end SSA.LoopConversion.SilentTransfer
