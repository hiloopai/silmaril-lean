module

public import Silmaril.SSA.ThreadLaws.Defs
public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed6.Thms
import Silmaril.Proofs.SSA.ThreadLaws.Nested

/-!
# Fork-join on raw thread trees in Neel Krishnaswami's *SSA v2*

These are new proofs about the unchanged port at `80df7eaef18731316a51ccf036a32b6eb662b033`.
The missing condition is also identified by Krishnaswami in `notes/concurrent/proofs-laws.md`
at `8b1cafb7222b70b267058771f45656953ae21437`. See `NOTICES/KrishnaswamiSSA`.

Substitution enters both branches of the inner fork. On the left the inner child stops,
its parent joins it and reaches bottom. On the right the child has no inhale outcome,
and the parent cannot join a running child. Deadlock is not divergence. The example
addresses the unrestricted tree field. In a typed fork, the child is already sequenced
with stop (`lean/SSA/Conc/Term.lean`).
-/

public section

namespace Silmaril.SSA.ThreadLaws.Nested

open _root_.SSA Nom SepAlg
open scoped ProdAlg

local instance : SepAlg (Part ℤ (Heap ℤ) T.Fml) :=
  (inferInstance : NomSepAlg ℤ (Part ℤ (Heap ℤ) T.Fml)).toSepAlg

/-- The parallel tree satisfies the safety premise on the empty part. -/
theorem safe_parallel (D : Finset ℤ) : Pool.SafeRet (Std.model ℤ).Mt T.sem D parallel emp :=
  Silmaril.Proofs.SSA.ThreadLaws.Nested.safe_parallel D

/-- The serial tree satisfies the same premise. -/
theorem safe_serial (D : Finset ℤ) : Pool.SafeRet (Std.model ℤ).Mt T.sem D serial emp :=
  Silmaril.Proofs.SSA.ThreadLaws.Nested.safe_serial D

/-- Two forks, a stop and a join reach bottom in the still environment. -/
theorem parallel_diverges (D : Finset ℤ) :
    Pool.DivAt (Std.model ℤ).Mt T.sem (Pool.Env.still Unit emp) D
      (Pool.Cfg.closed 0 parallel emp) () () :=
  Silmaril.Proofs.SSA.ThreadLaws.Nested.parallel_diverges D

/-- The only possible first step leads to a stalled pool without bottom. -/
theorem serial_not_diverges (D : Finset ℤ) :
    ¬ Pool.DivAt (Std.model ℤ).Mt T.sem (Pool.Env.still Unit emp) D
      (Pool.Cfg.closed 0 serial emp) () () :=
  Silmaril.Proofs.SSA.ThreadLaws.Nested.serial_not_diverges D

/-- The two safe instances of the raw fork-join equation disagree on `DivAt`. -/
theorem not_forkJoin : ¬ Ref.PoolEqT T parallel serial :=
  Silmaril.Proofs.SSA.ThreadLaws.Nested.not_forkJoin

/-- No choice of effects can satisfy all the pinned fields in the standard heap model. -/
theorem not_poolThreadLaws (Es : Ref.EffSem (Std.model ℤ)) (𝓔 : Ref.CEffAlg T) :
    ¬ Ref.PoolThreadLaws T Es 𝓔 :=
  fun h => not_forkJoin (h.forkJoin emptyF emptyF nestedBody blocked)

end Silmaril.SSA.ThreadLaws.Nested
