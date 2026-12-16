module

public import Silmaril.SSA.KrishnaswamiAtomic.Thms
public import Silmaril.SSA.KrishnaswamiCAS.Cat.Types.Thms
public import Silmaril.SSA.KrishnaswamiCAS.Conc.EffGens.Thms
public import Silmaril.SSA.KrishnaswamiCAS.Conc.EqLawSat.Thms
public import Silmaril.SSA.KrishnaswamiCAS.Conc.EraseSound.Thms
public import Silmaril.SSA.KrishnaswamiCAS.Conc.JudgSem.Thms
public import Silmaril.SSA.KrishnaswamiCAS.Nom.Restriction.Thms
public import Silmaril.SSA.KrishnaswamiCAS.RA.Atomic.Lock.Thms
public import Silmaril.SSA.KrishnaswamiCAS.RA.Atomic.Old.Thms
public import Silmaril.SSA.KrishnaswamiCAS.RA.Atomic.SafeNodes.Thms
public import Silmaril.SSA.KrishnaswamiCAS.RA.SafetyInst.Thms
public import Silmaril.SSA.KrishnaswamiCAS.Run.Restrict.Thms
public import Silmaril.SSA.KrishnaswamiCAS.Sig.AddOps.Thms
public import Silmaril.SSA.KrishnaswamiCAS.Thread.GhostStep.Thms
public import Silmaril.SSA.KrishnaswamiCAS.Thread.PoolFaultsIn.Thms
public import Silmaril.SSA.KrishnaswamiCAS.Thread.SafeD.Thms
public import Silmaril.SSA.KrishnaswamiCAS.Thread.ThrF.Thms

/-!
# Neel Krishnaswami’s SSA calculus with atomic triples and erased equations

All 669 topics of `ssa-v2` at `bed92cca65c5cd18f093585f182c6932944f0ddc`.
See `docs/ssa/ssa-v2/krishnaswami-cas.md` for the source index and examples.
The earlier proof of RA soundness remains available as `sound_ra`.
Use `sound_ra_direct` for the proof via the RA safety instance.
-/

namespace SSA.Marked.Ref

namespace CCtx
export SSA.Ref.CCtx9BA (er_plug_eeqv er_plug_den_eq)
end CCtx

namespace CCtxDer
export SSA.Ref.CCtxDer9BA (out_eq_of_er_eeqv out_eq_of_er_eeqv_any)
end CCtxDer

namespace CDerOn
export SSA.Ref.CDerOn9BA (sound_ra_direct)
end CDerOn

namespace Model
export SSA.Ref.ModelD16 (interpExt interpP_lift interpP_lift_envOf var_lift)
end Model

namespace ThrModel
export SSA.Ref.ThrModelD16 (thrEop interp)
end ThrModel

end SSA.Marked.Ref
