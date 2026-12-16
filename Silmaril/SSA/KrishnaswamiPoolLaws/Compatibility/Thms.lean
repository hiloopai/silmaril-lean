module

public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolFork.Thms

/-! SC names shared with the release-acquire layer of Neel Krishnaswami’s *ssa-v2*
at `0073283811a26494f0d9949b79fb87b73d97a6fe`. See `docs/ssa/ssa-v2/krishnaswami-pool-laws.md`. -/

-- Preserve earlier SC names and export the generalized run theorems.

namespace SSA.SC.Pool

export _root_.SSA.Pool (Both GoodM IsInl SyncM SyncStM beside_ids_reach beside_ids_tr both_two
  right_thread sound_two split_move split_sim_sound_via_parts split_step sync_untilM)

end SSA.SC.Pool

namespace SSA.SC.Pool.BStep

export _root_.SSA.Pool.BStep (ids_new)

end SSA.SC.Pool.BStep

namespace SSA.SC.Pool.Both

export _root_.SSA.Pool.Both (mk ok reach rec sound tr)

end SSA.SC.Pool.Both

namespace SSA.SC.Pool.GoodM

export _root_.SSA.Pool.GoodM (fits mk mono move rec safe step)

end SSA.SC.Pool.GoodM

namespace SSA.SC.Pool.GoodQ

export _root_.SSA.Pool.GoodQRev (goodM)

end SSA.SC.Pool.GoodQ

namespace SSA.SC.Pool.IsInl

export _root_.SSA.Pool.IsInl (head ne_inr)

end SSA.SC.Pool.IsInl

namespace SSA.SC.Pool.Known

export _root_.SSA.Pool.Known (split_at)

end SSA.SC.Pool.Known

namespace SSA.SC.Pool.LeS

export _root_.SSA.Pool.LeSRev (poolLe_via_shows poolLe₂_via_shows)

end SSA.SC.Pool.LeS

namespace SSA.SC.Pool.ShowsLeS

export _root_.SSA.Pool.ShowsLeS (poolLe poolLe₂ poolLe₂_valid)

end SSA.SC.Pool.ShowsLeS

namespace SSA.SC.Pool.Split

export _root_.SSA.Pool.Split (left_or_left left_or_left_out)

end SSA.SC.Pool.Split

namespace SSA.SC.Pool.Sync

export _root_.SSA.Pool.SyncRev (poolLe_via_syncM syncM)

end SSA.SC.Pool.Sync

namespace SSA.SC.Pool.SyncM

export _root_.SSA.Pool.SyncM (atBot eq_of_empty left mk mono move ne_inr no_inr poolLe poolLe_none
  rec right shadow step switch)

end SSA.SC.Pool.SyncM

namespace SSA.SC.Pool.SyncStM

export _root_.SSA.Pool.SyncStM (mk rec)

end SSA.SC.Pool.SyncStM

namespace SSA.SC.Pool.ValidRuns

export _root_.SSA.Pool.ValidRuns (sound_two)

end SSA.SC.Pool.ValidRuns
