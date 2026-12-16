module

public import Silmaril.SSA.Krishnaswami.Model.RALock.Thms
public import Silmaril.SSA.Krishnaswami.Model.RARefine.Thms
public import Silmaril.SSA.Krishnaswami599.Sig.ETm.Thms
public import Silmaril.SSA.Krishnaswami9BA.RA.Assn.Thms
public import Silmaril.SSA.Krishnaswami9BA.RA.EraseTyped.Thms
public import Silmaril.SSA.Krishnaswami9BA.RA.LawsAlong.Thms
public import Silmaril.SSA.Krishnaswami9BA.RA.Spec.Thms
public import Silmaril.SSA.KrishnaswamiB387.RA.LawsTree.Thms
public import Silmaril.SSA.KrishnaswamiB387.RA.ViewUpStd.Thms
public import Silmaril.SSA.KrishnaswamiCAS.Cat.Types.Thms
public import Silmaril.SSA.KrishnaswamiCAS.Nom.Restriction.Thms
public import Silmaril.SSA.KrishnaswamiCAS.RA.SafetyInst.Thms
public import Silmaril.SSA.KrishnaswamiCAS.Run.Restrict.Thms
public import Silmaril.SSA.KrishnaswamiCAS.Thread.GhostStep.Thms
public import Silmaril.SSA.KrishnaswamiCAS.Thread.ThrF.Thms
public import Silmaril.SSA.KrishnaswamiCASUse.RA.Atomic.InstCounter.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Nom.Option.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Par.GhostAlongTwo.Thms
public import Silmaril.SSA.KrishnaswamiDec16.RA.ConsTotLaws.Thms
public import Silmaril.SSA.KrishnaswamiDec16.RA.SafeTotLaws.Thms
public import Silmaril.SSA.KrishnaswamiMessage.RA.Atomic.InstMsg.Thms
public import Silmaril.SSA.KrishnaswamiMessage.SC.Defs
public import Silmaril.SSA.KrishnaswamiProtocols.Conc.AssnLaws.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.Sig.ThrSig.Thms

/-!
# Neel Krishnaswami’s SSA RA layer

This is the public import for `lean/SSA/RA.lean` in *ssa-v2* at
`a2ebf544f396e3308a97fe978015623e04822480`. See `docs/ssa/ssa-v2/krishnaswami-message.md`.
-/

-- Source spellings for existing constants. No instances are registered again.

namespace SSA.SC.CEqReg

export _root_.SSA.Ref.CEqReg9BA (ctxEq_ra)

end SSA.SC.CEqReg

namespace SSA.SC.CValidReg

export _root_.SSA.Ref.CValidReg9BA (exits_frame_ra outR_er_ra run_triple_er_ra run_triple_ra
  safeD_exit safeRet)

end SSA.SC.CValidReg

namespace SSA.SC.CValidRegT

export _root_.SSA.Ref.CValidRegT9BA (run_tripleTotal_er_ra run_tripleTotal_ra safeD_exit)

end SSA.SC.CValidRegT

namespace SSA.SC.Pool

export _root_.SSA.Pool (can_acquire_parts can_base_parts can_destroy_parts can_detach_parts
  can_fork_parts can_join_parts can_newlock_parts can_release_parts sub_ent_of_others
  sub_env_of_others sub_lock_of_others sub_thr_of_others)

end SSA.SC.Pool

namespace SSA.SC.Pool.FitsAt

export _root_.SSA.Pool.FitsAt (sub_thr)

end SSA.SC.Pool.FitsAt

namespace SSA.SC.Pool.Step

export _root_.SSA.Pool.Step (pool_mono_of_stays)

end SSA.SC.Pool.Step

namespace SSA.SC.PoolEqAt

export _root_.SSA.Ref.PoolEqAt9BA (ctxEq_ra)

end SSA.SC.PoolEqAt
