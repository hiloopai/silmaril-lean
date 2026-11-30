module

import Silmaril.Servers.Redis.Replication.Thms

namespace Silmaril.Proofs.Servers.Redis.Replication

open Silmaril.Servers.Redis Silmaril.Servers.Redis.Replication

/-! Two keys, repeated SET, missing and successful DEL, and reads between deliveries. -/
example :
    ∃ final, Admissible Store.empty
      [.primary ⟨0, .del [2] [], .integer 0⟩,
       .primary ⟨1, .set [1] [3], .ok⟩,
       .primary ⟨2, .set [1] [3], .ok⟩,
       .primary ⟨3, .set [2] [4], .ok⟩,
       .deliver 0,
       .deliver 1,
       .followerRead 4 [2] .null,
       .deliver 2,
       .primary ⟨5, .del [1] [], .integer 1⟩,
       .followerRead 6 [1] (.bulk [3]),
       .deliver 3,
       .followerRead 7 [1] .null,
       .followerRead 8 [2] (.bulk [4])] final ∧
      final.applied = 4 ∧ final.log = [.set [1] [3], .set [1] [3], .set [2] [4], .del [1]] := by
  refine ⟨?final, ?trace, ?applied, ?log⟩
  case trace =>
    apply Trace.cons (Step.primary (command := .del [2] []) trivial)
    apply Trace.cons (Step.primary (command := .set [1] [3]) trivial)
    apply Trace.cons (Step.primary (command := .set [1] [3]) trivial)
    apply Trace.cons (Step.primary (command := .set [2] [4]) trivial)
    apply Trace.cons (Step.deliver (by decide))
    apply Trace.cons (Step.deliver (by decide))
    apply Trace.cons (Step.followerRead _ [2])
    apply Trace.cons (Step.deliver (by decide))
    apply Trace.cons (Step.primary (command := .del [1] []) trivial)
    apply Trace.cons (Step.followerRead _ [1])
    apply Trace.cons (Step.deliver (by decide))
    apply Trace.cons (Step.followerRead _ [1])
    apply Trace.cons (Step.followerRead _ [2])
    exact .nil _
  · rfl
  · rfl

#print axioms Servers.Redis.Replication.trace_append_iff
#print axioms Servers.Redis.Replication.occurrence_ids
#print axioms Servers.Redis.Replication.delivery_index
#print axioms Servers.Redis.Replication.primary_projection
#print axioms Servers.Redis.Replication.primary_legal
#print axioms Servers.Redis.Replication.effect_log
#print axioms Servers.Redis.Replication.primary_replay
#print axioms Servers.Redis.Replication.follower_prefix
#print axioms Servers.Redis.Replication.follower_read_from_prefix
#print axioms Servers.Redis.Replication.catch_up
#print axioms Servers.Redis.Replication.stale_read_after_write

end Silmaril.Proofs.Servers.Redis.Replication
