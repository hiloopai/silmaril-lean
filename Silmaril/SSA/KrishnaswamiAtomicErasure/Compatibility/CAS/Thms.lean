module

public import Silmaril.SSA.KrishnaswamiAtomicErasure.RA.Atomic.StageExample.Thms

/-!
# Removing the ghost action from Neel Krishnaswami's CAS example

A Silmaril corollary of two *ssa-v2* theorems. See
`docs/ssa/ssa-v2/krishnaswami-atomic-erasure.md`.
-/

public section

namespace SSA.RunOrder.RAV.Atomic

open _root_.SSA.RAV _root_.SSA.RAV.Atomic
open _root_.SSA.Designated.RAV.Atomic (casOnce iThr interp)
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- From any frame and initial view, the ordinary outputs coincide. The annotated program's
own triple supplies the fault-freedom premise of stage erasure. -/
theorem casOnce_outR_eq_erased (m : Mem 𝔸) (V : RA.View 𝔸) :
    outR (machW 𝔸 (Counting.IFam 𝔸))
        (St.init (Tree.forget ((casOnce (𝔸 := 𝔸)).den
          (PUnit.unit : (interp 𝔸 (Counting.IFam 𝔸)).env []))), Views.init V) m =
      outR (SSA.RAV.Atomic.mach 𝔸)
        (St.init ((casOnce (𝔸 := 𝔸)).erased.den₀ (iThr 𝔸)
          ((interp 𝔸 (Counting.IFam 𝔸)).cenv .nil PUnit.unit)), Views.init V) m :=
  (CTm.outR_er_mach casOnce PUnit.unit (Views.init V) (casOnce_returns m V).1).1

end SSA.RunOrder.RAV.Atomic
