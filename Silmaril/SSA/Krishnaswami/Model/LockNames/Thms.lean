module

public import Silmaril.SSA.Krishnaswami.Model.LockNames.Part2.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Model.LockNames.Part3

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/LockNames.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA.LockNames

open Nom SepAlg Heap

open GhostHeap

open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- In the machine with the locks of `take`, the thread faults from `[l ↦ a, a ↦ 0]` with the lock
free, as it does in its reading. -/
theorem takeThread_faults_lock (l a : 𝔸) :
    (Machine.lockMachine (listLocks l)).Faults (takeThread l)
      (cell2 l a, (Free.some {()} : Free Unit)) :=
  proof_takeThread_faults_lock l a

end SSA.LockNames
