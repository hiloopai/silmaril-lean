module

public import Silmaril.Formats.Dasl.Car.Defs
import Silmaril.Formats.Car.Thms

@[expose] public section

namespace Silmaril.Formats.Dasl.Car

theorem checkedIndex_verified (file : File) :
    Silmaril.Formats.Car.IndexVerified sha256Verify (checkedIndex file) :=
  Silmaril.Formats.Car.checkedIndex_verified sha256Verify file

/-- A wholly verified file loses nothing to lookup-time filtering. -/
theorem checkedIndex_eq_index (file : File) (verified : blocksVerified file = true) (cid : Cid) :
    checkedIndex file cid = file.index cid :=
  Silmaril.Formats.Car.checkedIndex_eq_index sha256Verify file verified cid

theorem parseVerified?_checks {bytes : Bytes} {file : File} (hit : parseVerified? bytes = some file) :
    parse? bytes = some file ∧ blocksVerified file = true ∧ rootsPresent file = true := by
  unfold parseVerified? at hit
  cases h : parse? bytes <;> simp_all; grind

end Silmaril.Formats.Dasl.Car

end
