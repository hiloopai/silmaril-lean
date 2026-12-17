module

import Silmaril.SSA.DeterministicThrough.Model.Thms
import Silmaril.SSA.KrishnaswamiDetRuns.Thread.EffRBind.Thms
import Silmaril.SSA.KrishnaswamiPoolRunsTot.Thread.PoolTotDiv.Thms

/-! Derive the converse for total SC threads without requiring part support. -/

namespace SSA.ThroughLawsClient

open Nom Designated.Ref Designated.SC.Std
open scoped ProdAlg

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {D s : Finset A} {c d : (thr A).Tr X} {p : Part A (Heap A) (thr A).Fml}

-- The upper bound may need auxiliary names that the original thread does not use.
example (hc : Supports (↑D : Set A) c) (le : Pool.LeRet (model A).Mt (thr A).sem (D ∪ s) c d p)
    (hd : V4b3f8f5b.SC.Pool.DetR (model A).Mt (thr A).sem (D ∪ s) d p) :
    Pool.DetThruDone (model A).Mt (thr A).sem D c p := by
  have nb := V4b3f8f5b.SC.Pool.DetR.nbR Heap.w1 (Model.mt_persAct SSA.Std.localActD16 Heap.w1)
    mt_equivariant mt_noInvent (thr A).sem_smul mt_not_blocked le.valid'.sup hd
  have replay := SC.Pool.DetThruDone.standard le.valid'.sup hd
  exact Pool.DetThruDone.forget Heap.w1 mt_equivariant (thr A).sem_smul hc
    (SC.Pool.DetThruDone.of_le Heap.w1 mt_equivariant (thr A).sem_smul le (le.stuck.trans nb) replay)

-- The safety judgment supplies quiet nondivergence. The output includes the deadlock comparison.
example {lvl : (thr A).Fml → ℕ} {Q : PostT A (Heap A) (thr A).Fml X}
    {Sp : PostP A (Heap A) (thr A).Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (le : Pool.LeRet (model A).Mt (thr A).sem D c d p)
    (hd : V4b3f8f5b.SC.Pool.DetR (model A).Mt (thr A).sem D d p)
    (ht : (model A).Mt.SafeDTotRev True (thr A).sem lvl Q Sp D d p m O) :
    Pool.EquivRet (model A).Mt (thr A).sem D c d p := by
  have nb := V4b3f8f5b.SC.Pool.DetR.nbR Heap.w1 (Model.mt_persAct SSA.Std.localActD16 Heap.w1)
    mt_equivariant mt_noInvent (thr A).sem_smul mt_not_blocked le.valid'.sup hd
  have replay := Pool.DetThru.standard le.valid'.sup hd
  exact ⟨le, SC.Pool.DetThru.reverse_of_quiet Heap.w1 mt_equivariant (thr A).sem_smul le replay nb
    (fun _ g t T o sub _ _ => ht.not_div sub T t o g)⟩

end SSA.ThroughLawsClient
