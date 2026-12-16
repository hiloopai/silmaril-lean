module

public import Silmaril.SSA.KrishnaswamiRunSafety.RA.Atomic.StageErase.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRunSafety.RA.Atomic.StageErase

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/StageErase.lean
   Revision 1df3cb17934d33043540b19d20eeca6dc938c1b3. See docs/ssa/ssa-v2/krishnaswami-run-safety.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam : Type} [Nominal 𝔸 Fam]

theorem curC_smul {V : RA.View 𝔸} {m : CMem 𝔸 Fam} (h : CurC V m) (π : FinPerm 𝔸) :
    CurC (π • V) (π • m) :=
  proof_curC_smul h π

theorem curC_emp (V : RA.View 𝔸) : CurC V (emp : CMem 𝔸 Fam) :=
  proof_curC_emp V

/-- The view is current for a product exactly if it is for the factors: a piece of a cell has
its first timestamp. -/
theorem curC_join {V : RA.View 𝔸} {p q m : CMem 𝔸 Fam} (h : Join p q m) :
    CurC V m ↔ CurC V p ∧ CurC V q :=
  proof_curC_join h

end Atomic

end RAV

end SSA
