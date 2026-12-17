module

public import Silmaril.SSA.KrishnaswamiDetThruAll.Thread.DetThruAll.Thms
public import Silmaril.SSA.KrishnaswamiDetThru.Thms

/-! Neel Krishnaswami's SC thread interface at b0560279. The unchanged
declarations keep their original definitions. Both versioned pool spellings
resolve to the same declarations. See the [guide](../../../../docs/ssa/ssa-v2/krishnaswami-det-thru-all.md). -/

public section

namespace SSA.Vb0560279

namespace Machine
export _root_.SSA.V54a6cc9d.Machine (Along safeDTot_thrF acts_local_thrF)
end Machine

namespace Machine.Along
export _root_.SSA.V54a6cc9d.Machine.Along (refl step exit)
end Machine.Along

namespace Machine.LocalAct
export _root_.SSA.V54a6cc9d.Machine.LocalAct (step_alone)
end Machine.LocalAct

namespace SC.Pool
export _root_.SSA.V54a6cc9d.SC.Pool (sreach_noMv div_noMv not_step_empty not_div_empty reach_noMv_empty
  exists_end_of_not_div estep_thrF sreach_thrF reach_thrF good_thrF runsFirst_thrF)
end SC.Pool

namespace SC.Pool.Cfg
export _root_.SSA.V54a6cc9d.SC.Pool.Cfg (done_pool smul_done)
end SC.Pool.Cfg

namespace SC.Pool.DetThru
export _root_.SSA.V54a6cc9d.SC.Pool.DetThru (done_of_end not_div done_unique of_le forget conv mono)
end SC.Pool.DetThru

namespace SC.Pool.LeRet
export _root_.SSA.V54a6cc9d.SC.Pool.LeRet (sreach_end div_start)
end SC.Pool.LeRet

namespace SC.Pool.ShLe
export _root_.SSA.V54a6cc9d.SC.Pool.ShLe (names)
end SC.Pool.ShLe

namespace SC.Pool.Start
export _root_.SSA.V54a6cc9d.SC.Pool.Start (smul_done)
end SC.Pool.Start

namespace Sys.Sim
export _root_.SSA.V54a6cc9d.Sys.Sim (sreach)
end Sys.Sim

namespace Pool
export _root_.SSA.Vb0560279.SC.Pool (sreach_noMv div_noMv not_step_empty not_div_empty reach_noMv_empty
  exists_end_of_not_div estep_thrF sreach_thrF reach_thrF good_thrF runsFirst_thrF one_idle
  idle_prod_self idle_prod sreach_part_aux sreach_part seq_start_idle brel_done sreach_bind_of_end
  brel_done_smul sreach_fewer sreach_ret_done sreach_ret_inv detConv DetThru DetR DetConv)
end Pool

namespace Pool.Cfg
export _root_.SSA.Vb0560279.SC.Pool.Cfg (done_pool smul_done idle smul_idle done)
end Pool.Cfg

namespace Pool.DetR
export _root_.SSA.Vb0560279.SC.Pool.DetR (thru done_of_end done_unique)
end Pool.DetR

namespace Pool.DetThru
export _root_.SSA.Vb0560279.SC.Pool.DetThru (done_of_end not_div done_unique of_le forget conv thrF
  bind_end bind_shLe bind_sreach_done bind_shLe_done bind dagger_cut dagger mono)
end Pool.DetThru

namespace Pool.LeRet
export _root_.SSA.Vb0560279.SC.Pool.LeRet (sreach_end div_start)
end Pool.LeRet

namespace Pool.ShLe
export _root_.SSA.Vb0560279.SC.Pool.ShLe (names ret_done seq_covers seq_ends seq_infs seq_div)
end Pool.ShLe

namespace Pool.Start
export _root_.SSA.Vb0560279.SC.Pool.Start (smul_done resume_idle)
end Pool.Start

namespace Pool.ValidRuns
export _root_.SSA.Vb0560279.SC.Pool.ValidRuns (done_start)
end Pool.ValidRuns

end SSA.Vb0560279
