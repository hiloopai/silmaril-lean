module

public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Cell.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Cell.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

namespace ACell

variable {𝔸 : Type*} {Fam : Type*}

theorem proof_not_cjoin_full {a c : ACell Fam} {Q : Fam} {t : ℕ} : ¬ Cell.cjoin a (full Q t) c := by
  rintro ⟨-, -, -, -, h5⟩
  have := a.pos
  have := c.le
  rw [full_q] at h5
  linarith

end ACell

end SSA
