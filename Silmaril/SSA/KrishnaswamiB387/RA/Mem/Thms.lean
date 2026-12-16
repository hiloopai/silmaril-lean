module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Mem.Thms
public import Silmaril.SSA.KrishnaswamiDec16.RA.Laws.Thms
public import Silmaril.SSA.KrishnaswamiB387.RA.View.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Mem.lean
   Revision b38772309c535fd1b8fd0c80639f50b3617641aa. See docs/ssa/guides/ssa-krishnaswami-b387.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

/-! ## Memories -/

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- `a · (g · b)` is `b · (g · a)`. -/
theorem join_exchange {W : Type} [SepAlg W] {a b g u r n n' : W} (hu : Join g b u) (hn : Join a u n)
    (hr : Join g a r) (hn' : Join b r n') : n = n' :=
  join_swap hu hn hr hn'

end RAV

end SSA
