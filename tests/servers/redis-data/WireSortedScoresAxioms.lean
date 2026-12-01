module

import Silmaril.Servers.Redis.SortedSetArgv.Scores.Thms
import Silmaril.Servers.Redis.WireHistory.SortedScores.Thms
import Silmaril.Servers.Redis.WireExec.SortedScores.Thms
import all Silmaril.Servers.Redis.WireExec.SortedScores.Checks

open Silmaril.Servers.Redis

#print axioms Data.SortedSets.ScoreObservation.item_injective
#print axioms Data.SortedSets.ScoreObservation.reply_injective
#print axioms Data.SortedSets.zscore_step
#print axioms Data.SortedSets.zmscore_step

#print axioms SortedSetArgv.Scores.name_iff
#print axioms SortedSetArgv.Scores.decode_iff

#print axioms WireHistory.SortedScores.decode_inherited
#print axioms WireHistory.SortedScores.decode_selected
#print axioms WireHistory.SortedScores.inherited_unselected
#print axioms WireHistory.SortedScores.decode_iff
#print axioms WireHistory.SortedScores.decodeFrame_iff
#print axioms WireHistory.SortedScores.decodeLog_iff
#print axioms WireHistory.SortedScores.response_injective
#print axioms WireHistory.SortedScores.sortedSet_step_iff
#print axioms WireHistory.SortedScores.wireReplay_iff
#print axioms WireHistory.SortedScores.replay_occurrences
#print axioms WireHistory.SortedScores.wireOutcomes_iff

#print axioms WireExec.SortedScores.decodeClient_iff
#print axioms WireExec.SortedScores.complete_iff
#print axioms WireExec.SortedScores.wireReplay_iff
#print axioms WireExec.SortedScores.wireOutcomes_iff
#print axioms WireExec.SortedScores.replay_exec
#print axioms WireExec.SortedScores.queued_slots
#print axioms WireExec.SortedScores.mixedUnbatchedReplay
#print axioms WireExec.SortedScores.mixedExecReplay
#print axioms WireExec.SortedScores.mixedExecOccurrences
#print axioms WireExec.SortedScores.frameBoundaries
