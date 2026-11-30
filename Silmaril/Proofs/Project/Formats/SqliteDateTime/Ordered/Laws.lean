module

public import Silmaril.Project.Formats.SqliteDateTime.Ordered.Defs

public section

namespace Silmaril.Proofs.Project.Formats.SqliteDateTime.Ordered

open Silmaril.Formats.Sqlite.DateTime
open Silmaril.Machine.SQLite.DateTime.Institution
open Silmaril.Project.Formats.SqliteDateTime (Call observe)
open Silmaril.Project.Formats.SqliteDateTime.Ordered
open Silmaril.SQLite.Relational (SqlValue)

variable {Host : Type} {S : Signature}

theorem eval_value_iff (f : S.Symbol) (context : Context Host) (args : Call f.val)
    (value : SqlValue) :
    (model S).eval f context args (.ok value) ↔
      ∃ completed, context.Runs f.val args completed ∧ completed.result = .value value := by
  change (∃ completed, context.Runs f.val args completed ∧
    observe completed.result = some (.ok value)) ↔ _
  exact exists_congr fun completed => and_congr_right fun _ => by
    cases completed.result <;> simp [observe]

theorem eval_error_iff (f : S.Symbol) (context : Context Host) (args : Call f.val)
    (error : SqlError) :
    (model S).eval f context args (.error error) ↔
      ∃ completed, context.Runs f.val args completed ∧ completed.result = .sqlError error := by
  change (∃ completed, context.Runs f.val args completed ∧
    observe completed.result = some (.error error)) ↔ _
  exact exists_congr fun completed => and_congr_right fun _ => by
    cases completed.result <;> simp [observe]

theorem no_observation_iff (f : S.Symbol) (context : Context Host) (args : Call f.val) :
    (∀ outcome, ¬ (model S).eval f context args outcome) ↔
      ∀ completed, context.Runs f.val args completed →
        ∃ reason, completed.result = .unsupported reason := by
  constructor
  · intro noObservation completed run
    cases h : completed.result with
    | value value => exact (noObservation (.ok value) ⟨completed, run, by simp [h, observe]⟩).elim
    | sqlError err => exact (noObservation (.error err) ⟨completed, run, by simp [h, observe]⟩).elim
    | unsupported reason => exact ⟨reason, rfl⟩
  · rintro unsupported outcome ⟨completed, run, projected⟩
    obtain ⟨_, h⟩ := unsupported completed run
    simp [h, observe] at projected

end Silmaril.Proofs.Project.Formats.SqliteDateTime.Ordered
