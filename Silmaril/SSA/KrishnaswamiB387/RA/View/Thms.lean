module

public import Silmaril.SSA.KrishnaswamiDec16.RA.View.Thms
import Silmaril.SSA.KrishnaswamiDec16.RA.Laws.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/View.lean
   Revision b38772309c535fd1b8fd0c80639f50b3617641aa. See docs/ssa/guides/ssa-krishnaswami-b387.md. -/

@[expose] public section

namespace SSA

open Nom

namespace RA

namespace View

variable {𝔸 : Type}

variable [DecidableEq 𝔸]

variable [Infinite 𝔸]

omit [Infinite 𝔸] in
/-- A second timestamp at a location replaces the first. -/
theorem set_set (V : View 𝔸) (l : 𝔸) (t t' : ℕ) : (V.set l t).set l t' = V.set l t' :=
  SSA.RAV.set_set V l t t'

end View

end RA

end SSA
