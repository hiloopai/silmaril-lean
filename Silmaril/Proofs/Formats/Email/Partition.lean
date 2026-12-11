module

public import Silmaril.Formats.Email.Partition.Defs
public import Silmaril.Formats.Email.IMF.Wire.Thms

public section

namespace Silmaril.Proofs.Formats.Email.Partition

open Silmaril.Formats Silmaril.Formats.Email

theorem decode_scan {bytes : Bytes} {ast : PartitionedParser.Packed Email.Partition.EmailTag × ParseTree.Details}
    (h : Email.Partition.decode bytes = some ast) :
    ∃ frame, IMF.Wire.scan bytes.toList = some frame ∧ frame.wire = bytes.toList := by
  obtain ⟨frame, framed, _⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨frame, framed, IMF.Wire.scan_wire framed⟩

theorem plain_scan {bytes : Bytes} {reading : IMF.Message.Reading}
    (h : Eml.Plain.parse? bytes.data = some reading) :
    IMF.Wire.scan bytes.toList = some reading.frame := by
  have sound := Eml.Plain.parse_sound h
  cases sound with
  | plain framed _ _ => exact IMF.Wire.reads_scan framed

end Silmaril.Proofs.Formats.Email.Partition
