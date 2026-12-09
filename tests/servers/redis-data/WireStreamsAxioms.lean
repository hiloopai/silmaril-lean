module

import Silmaril.Servers.Redis.StreamArgv.Thms
import Silmaril.Servers.Redis.Data.Stream.AddNoMkstream.Thms
import Silmaril.Servers.Redis.WireHistory.Streams.Thms
import Silmaril.Servers.Redis.WireExec.Streams.Thms
import all Silmaril.Servers.Redis.WireExec.Streams.Checks

open Silmaril.Servers.Redis

#print axioms StreamArgv.name_iff
#print axioms StreamArgv.component_iff
#print axioms StreamArgv.id_iff
#print axioms StreamArgv.decode_nontrim
#print axioms StreamArgv.decodeAddTrim_eq
#print axioms StreamArgv.decode_xadd_nonNomkstream
#print axioms StreamArgv.decode_xaddTrim_preserved
#print axioms StreamArgv.decode_xaddNoMkstream_prefix
#print axioms StreamArgv.decode_xaddBareNoMkstream
#print axioms StreamArgv.decode_xaddNoMkstream_orders
#print axioms StreamArgv.decode_plainXadd
#print axioms StreamArgv.decode_iff
#print axioms StreamArgv.Generated.decode_iff

#print axioms WireHistory.Streams.decode_inherited
#print axioms WireHistory.Streams.decode_selected
#print axioms WireHistory.Streams.decode_nontrim
#print axioms WireHistory.Streams.decode_xadd_nonNomkstream
#print axioms WireHistory.Streams.decode_plainXadd
#print axioms WireHistory.Streams.inherited_unselected
#print axioms WireHistory.Streams.decode_iff
#print axioms WireHistory.Streams.decodeGenerated_inherited
#print axioms WireHistory.Streams.decodeGenerated_xadd_iff
#print axioms WireHistory.Streams.decodeFrameGenerated_iff
#print axioms WireHistory.Streams.decodeFrame_iff
#print axioms WireHistory.Streams.decodeFrame_xaddNoMkstream_error
#print axioms WireHistory.Streams.decodeLog_iff
#print axioms WireHistory.Streams.observedStep_eq
#print axioms WireHistory.Streams.inherited_step_iff
#print axioms WireHistory.Streams.stream_step_iff
#print axioms WireHistory.Streams.xtrimMaxLen_step_iff
#print axioms WireHistory.Streams.xtrimMinID_step_iff
#print axioms WireHistory.Streams.xaddMaxLen_step_iff
#print axioms WireHistory.Streams.xaddMinID_step_iff
#print axioms WireHistory.Streams.xaddNoMkstream_step_iff
#print axioms WireHistory.Streams.wireReplay_iff
#print axioms WireHistory.Streams.wireOutcomes_iff

#print axioms WireExec.Streams.decodeClient_iff
#print axioms WireExec.Streams.complete_iff
#print axioms WireExec.Streams.wireReplay_iff
#print axioms WireExec.Streams.wireOutcomes_iff
#print axioms WireExec.Streams.replay_exec

#print axioms WireExec.Streams.sampleCorrelation
#print axioms WireExec.Streams.execBothOrders
#print axioms WireExec.Streams.unbatchedReplay
#print axioms WireExec.Streams.queuedSlots
#print axioms WireExec.Streams.repeatedOccurrences
#print axioms WireExec.Streams.trimUnbatchedReplay
#print axioms WireExec.Streams.trimExecReplay
#print axioms WireExec.Streams.trimFifoOrigins
#print axioms WireExec.Streams.trimOccurrences
#print axioms WireExec.Streams.addTrimOccurrences
#print axioms WireExec.Streams.noMkstreamUnbatchedReplay
#print axioms WireExec.Streams.noMkstreamExecReplay
#print axioms WireExec.Streams.noMkstreamFifoOrigins
#print axioms WireExec.Streams.noMkstreamOccurrences
#print axioms WireExec.Streams.noMkstreamPostAndBareOccurrences
#print axioms WireExec.Streams.fifoOccurrences
#print axioms WireExec.Streams.generatedUnbatchedReplay
#print axioms WireExec.Streams.generatedExecReplay
#print axioms WireExec.Streams.generatedFifoOrigins
#print axioms WireExec.Streams.generatedOccurrences
#print axioms WireExec.Streams.generatedFrameRejection
#print axioms WireExec.Streams.rejectionBoundaries
#print axioms WireExec.Streams.framingAndExecRejection
#print axioms WireExec.Streams.excludedRoutes

#print axioms Data.Stream.AddNoMkstream.step_zero
#print axioms Data.Stream.AddNoMkstream.step_missing
#print axioms Data.Stream.AddNoMkstream.step_present
#print axioms Data.Stream.AddNoMkstream.step_wrongType
#print axioms Data.Stream.AddNoMkstream.step_maxLen_zero
#print axioms Data.Stream.AddNoMkstream.step_minID_above
#print axioms Data.Stream.AddNoMkstream.step_ok_xadd_stale
