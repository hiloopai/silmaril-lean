module

import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Rows.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Semantics.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Thms
import Silmaril.Formats.Parquet.Plain.Thms

open Silmaril.Formats.Arrow.RecursiveSchema

#print axioms readMessageFor_wire
#print axioms readFrameFor_wire
#print axioms Batch.First.wire
#print axioms Batch.Frame.wire
#print axioms Batch.Frame.region_exact
#print axioms Batch.Semantics.readFirstFor_wire
#print axioms Batch.Semantics.ObservationWire.packed_boolean_at
#print axioms Batch.Semantics.PresenceWire.required_at
#print axioms Batch.Rows.decode_wire
#print axioms Batch.Rows.readFirstFor_wire
#print axioms Batch.Rows.readFirst_wire
#print axioms Batch.Rows.project_total
#print axioms Silmaril.Formats.Parquet.Plain.decodeBoolean_ok_iff
