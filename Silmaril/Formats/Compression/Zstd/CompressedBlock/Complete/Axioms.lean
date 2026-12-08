module

import Silmaril.Formats.Compression.Zstd.CompressedBlock.Complete.Thms
import Silmaril.Formats.Compression.Zstd.SequenceTables.Repeat.Thms
import Silmaril.Formats.Compression.Zstd.FseTable.NCount.Thms
import Silmaril.Formats.Compression.Zstd.FseTable.Thms

#print axioms Silmaril.Formats.Compression.Zstd.FseTable.build_complete
#print axioms Silmaril.Formats.Compression.Zstd.FseTable.NCount.read_complete
#print axioms Silmaril.Formats.Compression.Zstd.SequenceTables.Repeat.resolve_complete
#print axioms Silmaril.Formats.Compression.Zstd.CompressedBlock.execute_complete_of
#print axioms Silmaril.Formats.Compression.Zstd.CompressedBlock.compressedBlockCompleteBounded_of
#print axioms Silmaril.Formats.Compression.Zstd.CompressedBlock.payloadComplete
open Silmaril.Formats.Compression.Zstd.CompressedBlock in
#print axioms compressedBlockCompleteBounded_of_execute
