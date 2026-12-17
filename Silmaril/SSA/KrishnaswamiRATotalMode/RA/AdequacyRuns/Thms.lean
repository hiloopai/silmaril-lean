module

public import Silmaril.SSA.KrishnaswamiNoUnifEnds.RA.AdequacyRuns.Thms

/-!
# Closed RA programs in the level reading

[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/RA/AdequacyRuns.lean` at
`1fa142a65bbc71a2af6027c6ee2c1b26ea4eb172`.
The signatures stay the same. In particular, `run_tripleTotal_ra` and
`run_tripleTotal_std` use level soundness. See the
[guide](../../../../../docs/ssa/ssa-v2/krishnaswami-ra-total-mode.md).
-/

public section
namespace SSA.TotalMode

namespace Ref
export Vccc6d3b1.Ref (scRuns_validRuns_exit scRuns_run_triple_ra raRuns_run_triple_ra scRuns_exits_frame_ra)

namespace CDerOn
export Va743ddf4.Ref.CDerOn (run_triple_ra run_tripleTotal_ra)
end CDerOn
end Ref

namespace RAV
export Va743ddf4.RAV (run_triple_std_ofLaws run_triple_std run_tripleTotal_std)
export V48b69ab8.RAV (run_triple_std_noUnif)
end RAV

end SSA.TotalMode
