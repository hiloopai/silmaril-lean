module

import Silmaril.SSA.KrishnaswamiAtomicErasure.Compatibility.CAS.Thms

/-!
Neel Krishnaswami's CAS example on the machine without ghost operations.
See `docs/ssa/ssa-v2/krishnaswami-atomic-erasure.md`.
-/

namespace SSA.RunOrder.RAV.Atomic

open SSA.RAV SSA.RAV.Atomic
open SSA.Designated.RAV.Atomic (casOnce iThr interp)
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

-- The executable cannot fault at any initial view and frame.
example (m : Mem 𝔸) (V : RA.View 𝔸) :
    ¬ RPoolFaults (SSA.RAV.Atomic.mach 𝔸)
      (St.init ((casOnce (𝔸 := 𝔸)).erased.den₀ (iThr 𝔸)
        ((interp 𝔸 (Counting.IFam 𝔸)).cenv .nil PUnit.unit)), Views.init V) m :=
  (casOnce_er_returns m V).1

-- If the CAS takes the value branch at exit, its result is 1, even with a nonempty frame.
example (m : Mem 𝔸) (V : RA.View 𝔸) (B : Finset 𝔸) (y : Val 𝔸) (V' : RA.View 𝔸) (m' : Mem 𝔸)
    (h : RPoolExitsV (SSA.RAV.Atomic.mach 𝔸)
      (St.init ((casOnce (𝔸 := 𝔸)).erased.den₀ (iThr 𝔸)
        ((interp 𝔸 (Counting.IFam 𝔸)).cenv .nil PUnit.unit)), Views.init V) m
      B (Sum.inl y) V' m') :
    y = Val.num 1 := by
  rcases (casOnce_er_returns m V).2 _ _ _ _ h with impossible | good
  · cases impossible
  · exact Sum.inl.inj good

-- The scheduler gives the same ordinary result before and after erasure.
example (m : Mem 𝔸) (V : RA.View 𝔸) :
    outR (machW 𝔸 (Counting.IFam 𝔸))
        (St.init (Tree.forget ((casOnce (𝔸 := 𝔸)).den
          (PUnit.unit : (interp 𝔸 (Counting.IFam 𝔸)).env []))), Views.init V) m =
      outR (SSA.RAV.Atomic.mach 𝔸)
        (St.init ((casOnce (𝔸 := 𝔸)).erased.den₀ (iThr 𝔸)
          ((interp 𝔸 (Counting.IFam 𝔸)).cenv .nil PUnit.unit)), Views.init V) m :=
  casOnce_outR_eq_erased m V

end SSA.RunOrder.RAV.Atomic
