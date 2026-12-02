module
public import Silmaril.Formats.Sqlite.File.Verdict.Defs
import Silmaril.Proofs.Formats.Sqlite.File.Verdict

/-! # Typed verdicts: what `parse?` admits

* `parse?` admits exactly the files at least a header long that meet no
  invalid and no unsupported condition (`parse?_isSome_iff`).
* `verdict` is `ok image` exactly when `parse?` returns `image` (`verdict_ok`).
* An `invalid` verdict is a header-long file that `parse?` rejects, and its
  reason's condition holds (`verdict_invalid`).
* An `unsupported` verdict is a file that `parse?` rejects, and its reason's
  condition holds. If the file is a header long, it meets no invalid condition
  (`verdict_unsupported`). So `verdict` reports `short` only for files shorter
  than the header.
* On a header-long file, any invalid condition gives an `invalid` verdict
  (`verdict_invalid_of_check`).
-/

public section
namespace Silmaril.Formats.Sqlite.File

/-- In range, a big-endian read of the file is its `fieldD` value. -/
theorem be?_eq_fieldD {s : Bytes} {o w : Nat} (h : o + w ≤ s.length) :
    (View.ofBytes s).be? o w = some (fieldD s o w) :=
  Proofs.Formats.Sqlite.File.Verdict.be?_eq h

theorem Invalid.mem_all (r : Invalid) : r ∈ Invalid.all :=
  Proofs.Formats.Sqlite.File.Verdict.Invalid.mem_all r

theorem Unsupported.mem_all (r : Unsupported) : r ∈ Unsupported.all :=
  Proofs.Formats.Sqlite.File.Verdict.Unsupported.mem_all r

/-- **`parse?` is characterized by the conditions.** -/
theorem parse?_isSome_iff {s : Bytes} :
    (parse? s).isSome = true ↔
      100 ≤ s.length ∧ (∀ r, Invalid.check s r = false) ∧ (∀ r, Unsupported.check s r = false) :=
  Proofs.Formats.Sqlite.File.Verdict.parse?_isSome_iff

theorem verdict_ok {s : Bytes} {i : Image} : verdict s = .ok i ↔ parse? s = some i :=
  Proofs.Formats.Sqlite.File.Verdict.verdict_ok

theorem verdict_invalid {s : Bytes} {r : Invalid} (h : verdict s = .invalid r) :
    parse? s = none ∧ 100 ≤ s.length ∧ Invalid.check s r = true :=
  Proofs.Formats.Sqlite.File.Verdict.verdict_invalid h

theorem verdict_unsupported {s : Bytes} {r : Unsupported} (h : verdict s = .unsupported r) :
    parse? s = none ∧ Unsupported.check s r = true ∧
      (100 ≤ s.length → ∀ r', Invalid.check s r' = false) :=
  Proofs.Formats.Sqlite.File.Verdict.verdict_unsupported h

/-- Invalid takes precedence: on a header-long file, an invalid condition is
never reported as unsupported or admitted. -/
theorem verdict_invalid_of_check {s : Bytes} {r : Invalid} (h100 : 100 ≤ s.length)
    (hr : Invalid.check s r = true) : ∃ r', verdict s = .invalid r' :=
  Proofs.Formats.Sqlite.File.Verdict.verdict_invalid_of_check h100 hr

end Silmaril.Formats.Sqlite.File
