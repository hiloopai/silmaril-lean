module

import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Rows.Thms

open Silmaril.Formats.Arrow.RecursiveSchema

#print axioms Stream.poll_wire
#print axioms Stream.readTraceFor_wire
#print axioms Stream.CursorChain.end_offset
#print axioms Stream.CursorChain.record_of_mem
#print axioms Stream.RecordWire.rows
#print axioms Stream.readTraceFor_eos
#print axioms Stream.readTraceFor_failure
#print axioms Stream.readFor_iff
#print axioms Stream.readFor_eos
#print axioms Stream.Events.readFor_wire
#print axioms Stream.Events.readFor_failure
#print axioms Stream.Events.readFor_checked_eos
#print axioms Stream.Events.readProjectedFor_wire
#print axioms Stream.Events.projectTrace_counts
#print axioms Stream.Events.projectTrace_rows
#print axioms Stream.readTrace_wire
