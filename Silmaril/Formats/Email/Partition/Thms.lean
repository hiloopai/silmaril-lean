module

public import Silmaril.Formats.Email.Partition.Defs
public import Silmaril.Formats.Category.Parser.Partition.Thms
import Silmaril.Proofs.Formats.Email.Partition

@[expose] public section

namespace Silmaril.Formats.Email.Partition

open PartitionedParser (Packed)
open ParseTree (Details)

def partitionedParser : PartitionedParser EmailTag :=
  PartitionedParser.ofDecoder decode rootTag

/-- The retained TBytes tree serializes to the original email wire. -/
theorem decode_lossless {bytes : Bytes} {ast : Packed EmailTag × Details}
    (h : PartitionedParser.checked decode bytes = some ast) :
    Bytes.ofList ast.1.tree.bytes = bytes :=
  PartitionedParser.ofDecoder_lossless decode rootTag h

/-- A successful decomposition uses the wire scanner's exact frame. -/
theorem decode_scan {bytes : Bytes} {ast : Packed EmailTag × Details}
    (h : decode bytes = some ast) :
    ∃ frame, IMF.Wire.scan bytes.toList = some frame ∧ frame.wire = bytes.toList :=
  Proofs.Formats.Email.Partition.decode_scan h

/-- The strict plain interpretation and the partition select the same source frame. -/
theorem plain_scan {bytes : Bytes} {reading : IMF.Message.Reading}
    (h : Eml.Plain.parse? bytes.data = some reading) :
    IMF.Wire.scan bytes.toList = some reading.frame :=
  Proofs.Formats.Email.Partition.plain_scan h

end Silmaril.Formats.Email.Partition
