module

public import Silmaril.Project.Formats.SqliteDateTime.Defs
public import Silmaril.Machine.SQLite.DateTime.Institution.Thms
import Silmaril.Formats.Sqlite.DateTime.Thms
import Silmaril.Proofs.Project.Formats.SqliteDateTime.Laws

public section

namespace Silmaril.Project.Formats.SqliteDateTime

open Silmaril.Machine.SQLite.DateTime.Institution

open Silmaril.Formats.Sqlite

variable {Context : Type} {S T : Signature}

theorem eval_iff (eval : DateTime.Evaluator Context) (f : S.Symbol) (context : Context)
    (args : Call f.val) (outcome : Outcome) :
    (model S eval).eval f context args outcome ↔
      observe (eval context (dispatch f.val) args) = some outcome := Iff.rfl

theorem eval_value_iff (eval : DateTime.Evaluator Context) (f : S.Symbol) (context : Context)
    (args : Call f.val) (value : Silmaril.SQLite.Relational.SqlValue) :
    (model S eval).eval f context args (.ok value) ↔
      eval context (dispatch f.val) args = .value value := by
  rw [eval_iff]
  cases eval context (dispatch f.val) args <;> simp [observe]

theorem eval_error_iff (eval : DateTime.Evaluator Context) (f : S.Symbol) (context : Context)
    (args : Call f.val) (error : DateTime.SqlError) :
    (model S eval).eval f context args (.error error) ↔
      eval context (dispatch f.val) args = .sqlError error := by
  rw [eval_iff]
  cases eval context (dispatch f.val) args <;> simp [observe]

theorem no_observation_iff (eval : DateTime.Evaluator Context) (f : S.Symbol) (context : Context)
    (args : Call f.val) :
    (∀ outcome, ¬ (model S eval).eval f context args outcome) ↔
      ∃ reason, eval context (dispatch f.val) args = .unsupported reason :=
  Silmaril.Proofs.Project.Formats.SqliteDateTime.no_observation_iff eval f context args

@[simp] theorem reduct_model (h : S ⊆ T) (eval : DateTime.Evaluator Context) :
    (model T eval).reduct h = model S eval := Model.reduct_ofEvaluator h _

/-- Satisfaction of every conjunction and negation of observations commutes with inclusion. -/
theorem holds_translate_iff (h : S ⊆ T) (eval : DateTime.Evaluator Context)
    (φ : Sentence S Context Call Outcome) :
    (φ.translate h).Holds (model T eval) ↔ φ.Holds (model S eval) := by
  rw [Sentence.holds_translate_iff, reduct_model]

/-- The rebased coordinate counts milliseconds in the signed Gregorian epoch day
and adds the millisecond of day. -/
theorem nominalMillis_splitIJD (jd : DateTime.IJD) :
    nominalMillis jd = (DateTime.splitIJD jd).1 * DateTime.msPerDay + (DateTime.splitIJD jd).2 := by
  have h := DateTime.splitIJD_reconstruct jd
  rw [DateTime.midnight, Int.add_assoc] at h
  exact Int.sub_eq_iff_eq_add'.2 h.symm

/-- Subtracting the suffix offset in SQLite gives the unique UTC candidate for the
generic fixed-offset zone. Both source iJD coordinates must be in range. -/
theorem fixedOffset_resolves (wall : DateTime.IJD) (offset : FixedOffset)
    (hWall : DateTime.validIJD wall = true)
    (hUtc : DateTime.validIJD (DateTime.applyTimezoneOffset wall offset.val) = true) :
    nominalMillis wall ∈ (fixedOffsetZone offset).localComplete ∧
      (fixedOffsetZone offset).candidates (nominalMillis wall) =
        {nominalMillis (DateTime.applyTimezoneOffset wall offset.val)} :=
  Silmaril.Proofs.Project.Formats.SqliteDateTime.fixedOffset_resolves wall offset hWall hUtc

end Silmaril.Project.Formats.SqliteDateTime
