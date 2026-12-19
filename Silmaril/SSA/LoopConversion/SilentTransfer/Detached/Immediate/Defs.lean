module

public import Silmaril.SSA.LoopConversion.SilentTransfer.Detached.Defs

/-! A sufficient check on the tree of one round of Neel Krishnaswami's
SSA-v2 loop. See [the notice](../../../../../../NOTICES/KrishnaswamiSSA/README.md). -/

@[expose] public section
namespace SSA.LoopConversion.SilentTransfer

open Pool Nom SepAlg Designated.SC.Std
open scoped ProdAlg

variable {A X Y : Type} [DecidableEq A] [Infinite A]

/-- A returning parent detaches each child immediately after its fork.
The worker can finish by base actions. The index is the outstanding
detach, if any. All branches of this structural test are well-founded. -/
inductive Immediate : Option A → (thr A).Tr X → Prop
  | ret (x : X) : Immediate none (Tree.ret x)
  | base {i : (model A).sig.Kind} {v : (model A).sig.Arg i}
      {κ : (thrSigF A (thr A).Fml (model A).sig).R ⟨.inl i, v⟩ → (thr A).Tr X} :
      (∀ b, Immediate none (κ b)) → Immediate none (Tree.node ⟨.inl i, v⟩ κ)
  | fork {P Q : (thr A).Fml}
      {κ : (thrSigF A (thr A).Fml (model A).sig).R ⟨.inr .fork, (P, Q)⟩ → (thr A).Tr X} :
      BaseToStop (κ (.inr .unit)) → (∀ i, Immediate (some i) (κ (.inl i))) →
      Immediate none (Tree.node ⟨.inr .fork, (P, Q)⟩ κ)
  | detach {i : A} {κ : (thrSigF A (thr A).Fml (model A).sig).R ⟨.inr .detach, i⟩ → (thr A).Tr X} :
      Immediate none (κ .unit) → Immediate (some i) (Tree.node ⟨.inr .detach, i⟩ κ)

end SSA.LoopConversion.SilentTransfer
