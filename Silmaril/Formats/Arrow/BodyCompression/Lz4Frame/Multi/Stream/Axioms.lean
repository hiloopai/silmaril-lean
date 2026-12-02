module

import Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Stream.Thms
import Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Thms
import Silmaril.Formats.Compression.Lz4Frame.Multi.Thms

open Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi

#print axioms Silmaril.Formats.Compression.Lz4Frame.Multi.decodeCounted_sound
#print axioms readBody_sound
#print axioms BodyWire.buffer_at
#print axioms Stream.readNext_sound
#print axioms Stream.Record.event_agrees
#print axioms Stream.Prefix.bounds
#print axioms Stream.readNext_eos
#print axioms Stream.admit_exact
#print axioms Stream.readAll_exact
#print axioms Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Stream.readAllLinked
#print axioms Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Stream.readNextLinked_eos
