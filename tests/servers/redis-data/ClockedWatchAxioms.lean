module

import Silmaril.Servers.Redis.ClockedTransaction.Watch.Thms
import Silmaril.Servers.Redis.ClockedTransaction.Watch.Overlap.Thms

open Silmaril.Servers.Redis.ClockedTransaction.Watch

#print axioms add_duplicate
#print axioms add_order
#print axioms clear_order
#print axioms clear_peer
#print axioms expired_iff
#print axioms preflight_iff
#print axioms invalidated_member
#print axioms invalidated_unblocked
#print axioms retained_break
#print axioms deliver_invalidated
#print axioms deliver_survivor
#print axioms deliver_peer
#print axioms deliverAll_peer
#print axioms passive_or_active_delete
#print axioms set_invalidates
#print axioms slot_frame
#print axioms batch_frame
#print axioms add_unique
#print axioms clear_unique
#print axioms deliver_unique
#print axioms slot_other_db
#print axioms watch_inside
#print axioms watch_register
#print axioms idle_controls
#print axioms dirty_exec
#print axioms watch_abort
#print axioms bad_exec
#print axioms discard_open
#print axioms watch_dirty_command
#print axioms queue_unwatch
#print axioms idle_unwatch
#print axioms exec_body
#print axioms entries_peer
#print axioms dispatch_peer
#print axioms sample_due
#print axioms dispatch_b4
#print axioms advance_b4
#print axioms sample_b4
#print axioms Legacy.dispatch_legacy
