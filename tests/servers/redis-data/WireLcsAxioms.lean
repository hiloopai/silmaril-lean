module

import Silmaril.Servers.Redis.Data.Lcs.Thms
import Silmaril.Servers.Redis.LcsArgv.Thms
import Silmaril.Servers.Redis.Resp.Thms
import Silmaril.Servers.Redis.Wire.Thms
import Silmaril.Servers.Redis.WireHistory.Thms
import Silmaril.Servers.Redis.WireHistory.Lcs.Thms
import Silmaril.Servers.Redis.WireExec.Thms
import Silmaril.Servers.Redis.WireExec.Lcs.Thms
import all Silmaril.Servers.Redis.WireExec.Lcs.Checks

open Silmaril.Servers.Redis

#print axioms Data.Lcs.atomic_preserves_store
#print axioms Data.Lcs.align_eq
#print axioms Data.Lcs.witness_isLcs
#print axioms Data.Lcs.idx_of_prepare
#print axioms Data.Lcs.index_fit
#print axioms Data.Lcs.index_widths
#print axioms Data.Lcs.workspace_index_bound

#print axioms LcsArgv.decode_iff
#print axioms LcsArgv.wrongArity_iff
#print axioms LcsArgv.argv_length

#print axioms Resp.readFrameAt_iff
#print axioms Wire.readFrameAt_iff
#print axioms WireHistory.decodeLogWithAt_iff
#print axioms WireHistory.replayWith_occurrencesAt
#print axioms WireHistory.wireOutcomesWithAt_iff
#print axioms WireExec.control_readAt_iff
#print axioms WireExec.decodePrefixWithAt_iff
#print axioms WireExec.decodeClientWithAt_iff
#print axioms WireExec.prefix_slotsWithAt
#print axioms WireExec.completeWithAt_iff
#print axioms WireExec.wireOutcomesWithAt_iff
#print axioms WireExec.replay_execWithAt

#print axioms WireHistory.Lcs.decode_inherited
#print axioms WireHistory.Lcs.decode_selected
#print axioms WireHistory.Lcs.inherited_unselected
#print axioms WireHistory.Lcs.decode_iff
#print axioms WireHistory.Lcs.decodeFrame_iff
#print axioms WireHistory.Lcs.decodeLog_iff
#print axioms WireHistory.Lcs.reply_injective
#print axioms WireHistory.Lcs.response_injective
#print axioms WireHistory.Lcs.observedStep_eq
#print axioms WireHistory.Lcs.inherited_step_iff
#print axioms WireHistory.Lcs.lcs_response_iff
#print axioms WireHistory.Lcs.lcs_step_iff
#print axioms WireHistory.Lcs.wrong_type_first
#print axioms WireHistory.Lcs.invalid_minimum_before_workspace
#print axioms WireHistory.Lcs.frame_step_iff
#print axioms WireHistory.Lcs.wireReplay_iff
#print axioms WireHistory.Lcs.replay_occurrences
#print axioms WireHistory.Lcs.wireOutcomes_iff

#print axioms WireExec.Lcs.decodeClient_iff
#print axioms WireExec.Lcs.complete_iff
#print axioms WireExec.Lcs.wireReplay_iff
#print axioms WireExec.Lcs.wireOutcomes_iff
#print axioms WireExec.Lcs.replay_exec
#print axioms WireExec.Lcs.lcs_slot_iff

#print axioms WireExec.Lcs.mixedUnbatchedReplay
#print axioms WireExec.Lcs.mixedExecReplay
#print axioms WireExec.Lcs.mixedExecOccurrences
#print axioms WireExec.Lcs.bulkAndWorkspaceBoundaries
