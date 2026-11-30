module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Writer.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Writer.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Writer

/-- A representable signed index fits its complete wire word and decodes
back to the same mathematical integer. -/
theorem index_word_exact {width : IndexWidth} {index : Int} (fits : Representable width index) :
    indexWord width index < 2 * signBit width ∧ signedWord width (indexWord width index) = index :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Writer.index_word_exact fits

/-- Checked output recovers the supplied schema widths, ordered full
bases, original signed index slots and their exact typed batches through EOS. -/
theorem emit_roundtrip {limits : Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) :
    ∃ bases batches, bases.Perm input.bases ∧ bases.map Prod.fst = input.baseOrder ∧
      reference input = some batches ∧
      batches.map (List.map ObservedColumn.indices?) = input.records.map (List.map RecordColumn.indices?) ∧
      Signed.read limits wire = .ok ⟨input.fields, bases, batches, .eos (wire.len - 8)⟩ :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Writer.emit_roundtrip written

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Writer
