module

public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolForget.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolResume.Thms

/-! SC names shared with the release-acquire layer of Neel Krishnaswami’s *ssa-v2*
at `5f29657e4c03b9bd407e591ba9a912bad3c82c35`. See `docs/ssa/ssa-v2/krishnaswami-runs.md`. -/

-- Preserve earlier SC names and export the generalized run theorems.

namespace SSA.SC.Pool

export _root_.SSA.Pool (FRelGood FRelOf FrInv FrRelSafe FrRelOf FrSound Ok Sound Waits
  entry_of_join frInv_safeRet frInv_sound frame_reach_safe frame_sim_safe frame_sim_of
  lock_of_cell not_step_of_waits replace_div_sound replace_ends_sound replace_infs_sound
  replace_reach_sound resume_split_via_sound resume_split_b_via_sound resume_split_b_of
  resume_split_sound safeDF_of_not_thrFault split_sim_via_sound split_sim_sound step_acquire
  step_base step_destroy step_detach step_fork step_join step_newlock step_release step_stop
  step_thread trichotomy unframe_reach_safe unframe_sim_safe unframe_sim_of waits_of_dead)

end SSA.SC.Pool

namespace SSA.SC.Pool.FrInv

export _root_.SSA.Pool.FrInv (mk move rec self step unfold)

end SSA.SC.Pool.FrInv

namespace SSA.SC.Pool.FrRelOf

export _root_.SSA.Pool.FrRelOf (atBot_iff done one out rec thr)

end SSA.SC.Pool.FrRelOf

namespace SSA.SC.Pool.FrRelSafe

export _root_.SSA.Pool.FrRelSafe (one)

end SSA.SC.Pool.FrRelSafe

namespace SSA.SC.Pool.Good

export _root_.SSA.Pool.GoodRev (ok sound)

end SSA.SC.Pool.Good

namespace SSA.SC.Pool.LeS

export _root_.SSA.Pool.LeSRev (replace_via_sound)

end SSA.SC.Pool.LeS

namespace SSA.SC.Pool.Ok

export _root_.SSA.Pool.Ok (fits mk nofault rec sup)

end SSA.SC.Pool.Ok

namespace SSA.SC.Pool.ShowsLeS

export _root_.SSA.Pool.ShowsLeS (replace)

end SSA.SC.Pool.ShowsLeS

namespace SSA.SC.Pool.Sound

export _root_.SSA.Pool.Sound (halt here mono move of_known reach step thread tr)

end SSA.SC.Pool.Sound

namespace SSA.SC.Pool.Step

export _root_.SSA.Pool.Step (split_right_via_ok split_right_of unframe_via_ok unframe_of)

end SSA.SC.Pool.Step

namespace SSA.SC.Pool.Waits

export _root_.SSA.Pool.Waits (acquire act join not_step rec)

end SSA.SC.Pool.Waits
