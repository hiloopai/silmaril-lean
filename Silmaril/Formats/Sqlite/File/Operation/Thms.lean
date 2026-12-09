module

public import Silmaril.Formats.Sqlite.File.Operation.Defs

/-! # Basic laws for the SQLite file operation boundary -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.File.Operation

namespace Outcome

variable {α β unsupported invalid : Type}

@[simp] theorem map_ok (f : α → β) (value : α) :
    (Outcome.ok value : Outcome α unsupported invalid).map f = .ok (f value) := rfl

@[simp] theorem bind_ok (value : α) (next : α → Outcome β unsupported invalid) :
    (Outcome.ok value : Outcome α unsupported invalid).bind next = next value := rfl

end Outcome

/-- Byte admission reports malformed exactly when SQLite's file reader rejects
the snapshot. -/
theorem readOnlyAdmit_invalid_iff (snapshot : ByteSnapshot) :
    readOnlyAdmit snapshot = .invalid .malformed ↔ File.read? snapshot.bytes = none := by
  cases h : File.read? snapshot.bytes <;> simp [readOnlyAdmit, h]

/-- Any rebuild certificate carries the observation-preservation equality. -/
theorem RebuildCertificate.preserves {observation : Type}
    (certificate : RebuildCertificate observation) :
    certificate.outputObservation = certificate.sourceObservation :=
  certificate.verified

/-- Any relational rebuild certificate carries the caller-supplied relation. -/
theorem RebuildRelationCertificate.preserves {observation : Type}
    {related : observation → observation → Prop}
    (certificate : RebuildRelationCertificate observation related) :
    related certificate.outputObservation certificate.sourceObservation :=
  certificate.verified

/-- If relational observation verification returns a certificate, that
certificate states the caller-supplied relation between output and source
observations. -/
theorem verifyObservationBy_ok_preserves {observation unsupported invalid : Type}
    {related : observation → observation → Prop} [DecidableRel related]
    {observe : ByteSnapshot → Outcome observation unsupported invalid} {mismatch : invalid}
    {source output : ByteSnapshot} {certificate : RebuildRelationCertificate observation related}
    (_h : verifyObservationBy related observe mismatch source output =
      (Outcome.ok certificate :
        Outcome (RebuildRelationCertificate observation related) unsupported invalid)) :
    related certificate.outputObservation certificate.sourceObservation := by
  exact certificate.preserves

/-- If observation verification returns a certificate, that certificate states
that source and output observations are equal. -/
theorem verifyObservation_ok_preserves {observation unsupported invalid : Type} [DecidableEq observation]
    {observe : ByteSnapshot → Outcome observation unsupported invalid} {mismatch : invalid}
    {source output : ByteSnapshot} {certificate : RebuildCertificate observation}
    (_h : verifyObservation observe mismatch source output =
      (Outcome.ok certificate : Outcome (RebuildCertificate observation) unsupported invalid)) :
    certificate.outputObservation = certificate.sourceObservation := by
  exact certificate.preserves

end Silmaril.Formats.Sqlite.File.Operation
