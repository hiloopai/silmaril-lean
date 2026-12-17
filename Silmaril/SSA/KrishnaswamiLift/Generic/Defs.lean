module

public import Silmaril.SSA.KrishnaswamiPartialRo.Conc.Rules.Thms

/-!
The generic concurrent calculus in Neel Krishnaswami's *ssa-v2* at
`2cf150eaba886f3be0bd3ebb420418dd3dac3aef` uses the effect algebra,
judgements and laws from `ff77e904` and the partial read-only rule
from `60339516`. These exports refer to their existing declarations.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.V2cf150ea.Ref

export SSA.Vff77e904.Ref (CEffAlg CJudg CLaw)
export SSA.V60339516.Ref (CDer CDerOn CEq CStep)

end SSA.V2cf150ea.Ref
