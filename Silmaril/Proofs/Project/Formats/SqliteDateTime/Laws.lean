module

public import Silmaril.Project.Formats.SqliteDateTime.Defs
import Silmaril.Formats.Sqlite.DateTime.Thms

public section

namespace Silmaril.Proofs.Project.Formats.SqliteDateTime

open Silmaril.Project.Formats.SqliteDateTime
open Silmaril.Machine.SQLite.DateTime.Institution

open Silmaril.Formats.Sqlite

theorem no_observation_iff {Context : Type} {S : Signature} (eval : DateTime.Evaluator Context)
    (f : S.Symbol) (context : Context) (args : Call f.val) :
    (∀ outcome, ¬ (model S eval).eval f context args outcome) ↔
      ∃ reason, eval context (dispatch f.val) args = .unsupported reason := by
  change (∀ outcome, observe (eval context (dispatch f.val) args) ≠ some outcome) ↔ _
  cases eval context (dispatch f.val) args with
  | value value =>
    simp only [observe, reduceCtorEq, exists_false, iff_false]
    exact fun h => h (.ok value) rfl
  | sqlError error =>
    simp only [observe, reduceCtorEq, exists_false, iff_false]
    exact fun h => h (.error error) rfl
  | unsupported reason => simp [observe]

theorem fixedOffset_resolves (wall : DateTime.IJD) (offset : FixedOffset)
    (hWall : DateTime.validIJD wall = true)
    (hUtc : DateTime.validIJD (DateTime.applyTimezoneOffset wall offset.val) = true) :
    nominalMillis wall ∈ (fixedOffsetZone offset).localComplete ∧
      (fixedOffsetZone offset).candidates (nominalMillis wall) =
        {nominalMillis (DateTime.applyTimezoneOffset wall offset.val)} := by
  let utc := DateTime.applyTimezoneOffset wall offset.val
  have hOffset : wall - utc = offset.val * 60000 := by
    simpa only [Int.mul_comm 60000 offset.val] using DateTime.timezoneOffset_exact wall offset.val
  have hReading : nominalMillis utc + offset.val * 60000 = nominalMillis wall := by
    simp only [nominalMillis, ← hOffset]
    omega
  have toGrid (jd : DateTime.IJD) (h : DateTime.validIJD jd = true) : OnGrid (nominalMillis jd) := by
    rwa [OnGrid, nominalMillis, ← Int.add_sub_assoc, Int.add_comm DateTime.unixEpoch jd,
      Int.add_sub_cancel]
  have wallOnGrid := toGrid wall hWall
  have utcOnGrid := toGrid utc hUtc
  have hInverse : nominalMillis wall - offset.val * 60000 = nominalMillis utc := by omega
  constructor
  · exact ⟨wallOnGrid, hInverse ▸ utcOnGrid⟩
  · ext instant
    change ((if OnGrid instant ∧ OnGrid (instant + offset.val * 60000) then
        some (instant + offset.val * 60000) else none) = some (nominalMillis wall)) ↔
      instant = nominalMillis utc
    constructor
    · intro h
      split at h
      · have := Option.some.inj h
        omega
      · cases h
    · rintro rfl
      rw [hReading, ite_eq_left ⟨utcOnGrid, wallOnGrid⟩]

end Silmaril.Proofs.Project.Formats.SqliteDateTime
