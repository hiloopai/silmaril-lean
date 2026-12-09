module

public import Silmaril.Formats.Sqlite.Integrity.Integrated.Operation.Defs

/-! # Laws for the integrated operation bridge -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Integrity.Integrated.Operation

open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Integrity
open Silmaril.Formats.Sqlite.File.Operation (ByteSnapshot)

/-- Operation admission is exactly the existing integrated extraction theorem. -/
theorem admit_ok_iff (interp : Interpretation) (snapshot : ByteSnapshot) (e : Extraction) :
    admit interp snapshot = .ok e ↔ Extracted interp snapshot.bytes e := by
  constructor
  · intro h
    unfold admit at h
    cases hx : extract? interp snapshot.bytes with
    | ok found =>
      have hfound : found = e := by simpa [admit, hx] using h
      subst e
      exact (extract?_eq_ok_iff interp snapshot.bytes found).mp hx
    | error gap => simp [hx] at h
  · intro h
    have hx := (extract?_eq_ok_iff interp snapshot.bytes e).mpr h
    simp [admit, hx]

/-- The reporting operation passes exactly when the existing integrated spec
holds. -/
theorem report_pass_iff (profile : Profile) (interp : Interpretation) (snapshot : ByteSnapshot) :
    report profile interp snapshot = .ok () ↔ Spec profile interp snapshot.bytes := by
  constructor
  · intro h
    unfold report at h
    cases hc : check profile interp snapshot.bytes with
    | pass => exact (check_pass_iff profile interp snapshot.bytes).mp hc
    | unsupported gap => simp [hc] at h
    | invalid failure => simp [hc] at h
  · intro h
    have hc := (check_pass_iff profile interp snapshot.bytes).mpr h
    simp [report, hc]

/-- Observation succeeds exactly when some integrated extraction realizes that
observation. -/
theorem observe_ok_iff (interp : Interpretation) (snapshot : ByteSnapshot) (obs : Observation) :
    observe interp snapshot = .ok obs ↔
      ∃ e, Extracted interp snapshot.bytes e ∧ observation interp e = obs := by
  constructor
  · intro h
    unfold observe at h
    cases ha : admit interp snapshot with
    | ok e =>
      simp [ha] at h
      exact ⟨e, (admit_ok_iff interp snapshot e).mp ha, h⟩
    | unsupported gap => simp [ha] at h
    | invalid impossible => cases impossible
    | io failure => simp [ha] at h
  · rintro ⟨e, he, hobs⟩
    have ha := (admit_ok_iff interp snapshot e).mpr he
    simp [observe, ha, hobs]

/-- If VACUUM rebuild verification returns a certificate, its source and output
observations are equal. -/
theorem verifyRebuild_ok_preserves {interp : Interpretation} {source output : ByteSnapshot}
    {certificate : File.Operation.RebuildCertificate Observation}
    (_h : verifyRebuild interp source output = .ok certificate) :
    certificate.outputObservation = certificate.sourceObservation := by
  exact certificate.verified

end Silmaril.Formats.Sqlite.Integrity.Integrated.Operation
