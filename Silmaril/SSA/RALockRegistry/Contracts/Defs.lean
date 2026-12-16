module

public import Silmaril.SSA.RALockRegistry.Literal.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed6.Thms

/-! Transfer Neel Krishnaswami's partial safety contracts through
dynamic registration in the standard pool. See NOTICES/KrishnaswamiSSA
and the topic guide. -/

@[expose] public section

namespace SSA.RALockRegistry

open Nom SepAlg RAModelBridge
open scoped Pointwise ProdAlg

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {root : A} {c : (Std.thr A).Tr X} {h g : Heap A} {m : Memory A} {D B : Finset A}
  {Q : Finset A → Set (X × Part A (Heap A) (Std.Fml A))}

/-- Start the dynamic scheduler with a specified finite reservation.
Taking D = insert root (supp m.heap) gives RAModelBridge.startAt. -/
noncomputable def startKnown (c : (Std.thr A).Tr X) (m : Memory A) (D : Finset A) : Config A X :=
  ⟨St.init (Tree.forget c), m, D⟩

end SSA.RALockRegistry
