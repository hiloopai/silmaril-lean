module

public import Silmaril.Project.Formats.SqliteDateTime.Ordered.Defs
public import Silmaril.Machine.SQLite.DateTime.Institution.Thms
import Silmaril.Proofs.Project.Formats.SqliteDateTime.Ordered.Laws

public section

namespace Silmaril.Project.Formats.SqliteDateTime.Ordered

open Silmaril.Formats.Sqlite.DateTime
open Silmaril.Formats.Sqlite.DateTime.Effects
open Silmaril.Machine.SQLite.DateTime.Institution
open Silmaril.SQLite.Relational (SqlValue)

variable {Host : Type} {S T : Signature}

theorem eval_iff (f : S.Symbol) (context : Context Host) (args : Call f.val)
    (outcome : Outcome) :
    (model S).eval f context args outcome ↔
      ∃ completed : Completed Host,
        Interaction.Runs context.allows
          (SQL.eval context.policy context.cache (dispatch f.val) args)
          context.initial completed.trace (completed.result, completed.cache) completed.final ∧
        observe completed.result = some outcome := Iff.rfl

/-- This includes SQL NULL via `value = .null`. -/
theorem eval_value_iff (f : S.Symbol) (context : Context Host) (args : Call f.val)
    (value : SqlValue) :
    (model S).eval f context args (.ok value) ↔
      ∃ completed, context.Runs f.val args completed ∧ completed.result = .value value :=
  Proofs.Project.Formats.SqliteDateTime.Ordered.eval_value_iff f context args value

theorem eval_error_iff (f : S.Symbol) (context : Context Host) (args : Call f.val)
    (error : SqlError) :
    (model S).eval f context args (.error error) ↔
      ∃ completed, context.Runs f.val args completed ∧ completed.result = .sqlError error :=
  Proofs.Project.Formats.SqliteDateTime.Ordered.eval_error_iff f context args error

/-- This also holds if the request interpretation admits no completed run.
Different completed runs may have different unsupported reasons. -/
theorem no_observation_iff (f : S.Symbol) (context : Context Host) (args : Call f.val) :
    (∀ outcome, ¬ (model S).eval f context args outcome) ↔
      ∀ completed, context.Runs f.val args completed →
        ∃ reason, completed.result = .unsupported reason :=
  Proofs.Project.Formats.SqliteDateTime.Ordered.no_observation_iff f context args

@[simp] theorem reduct_model (h : S ⊆ T) :
    (model T : Model T (Context Host) Call Outcome).reduct h = model S :=
  Model.reduct_ofEvaluator h _

/-- Every sentence over the smaller signature keeps its truth under translation. -/
theorem holds_translate_iff (h : S ⊆ T) (φ : Sentence S (Context Host) Call Outcome) :
    (φ.translate h).Holds (model T) ↔ φ.Holds (model S) := by
  rw [Sentence.holds_translate_iff, reduct_model]

end Silmaril.Project.Formats.SqliteDateTime.Ordered
