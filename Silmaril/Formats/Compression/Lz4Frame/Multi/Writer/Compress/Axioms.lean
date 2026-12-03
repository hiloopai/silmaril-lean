module

import Silmaril.Formats.Compression.Lz4Frame.Multi.Writer.Compress.Thms
import Silmaril.Formats.Compression.Lz4Raw.Run.Thms

open Silmaril.Formats.Compression.Lz4Frame.Multi.Writer.Compress

#print axioms Silmaril.Formats.Compression.Lz4Raw.Run.encode_size
#print axioms choose_size
#print axioms assemble_size
#print axioms emit_readback
#print axioms emitPrepared_readback
#print axioms emit_wire
#print axioms BlockWire.output
#print axioms BlocksWire.reconstruct
#print axioms BlocksWire.block_at
