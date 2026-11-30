module

public import Silmaril.Formats.Sqlite.DateTime.Effects.Interaction.Defs
import Silmaril.Proofs.Formats.Sqlite.DateTime.Effects.Interaction.Laws

public section

namespace Silmaril.Formats.Sqlite.DateTime.Effects.Interaction

variable {α β σ : Type} {allows wider : Allows σ}

theorem run_iff (handler : Handler σ) {program : Interaction α} {before after : σ}
    {trace : List Event} {result : α} :
    run handler program before = some (trace, result, after) ↔
      Runs handler.graph program before trace result after :=
  Proofs.Formats.Sqlite.DateTime.Effects.Interaction.run_iff handler

theorem refine (sub : ∀ state request reply next,
    allows state request reply next → wider state request reply next)
    {program : Interaction α} {before after : σ} {trace : List Event} {result : α}
    (h : Runs allows program before trace result after) :
    Runs wider program before trace result after :=
  Proofs.Formats.Sqlite.DateTime.Effects.Interaction.refine sub h

theorem total (h : allows.Total) (program : Interaction α) (state : σ) :
    ∃ trace result final, Runs allows program state trace result final :=
  Proofs.Formats.Sqlite.DateTime.Effects.Interaction.total h program state

theorem functional (h : allows.Functional)
    {program : Interaction α} {before afterLeft afterRight : σ}
    {left right : List Event} {resultLeft resultRight : α}
    (l : Runs allows program before left resultLeft afterLeft)
    (r : Runs allows program before right resultRight afterRight) :
    left = right ∧ resultLeft = resultRight ∧ afterLeft = afterRight :=
  Proofs.Formats.Sqlite.DateTime.Effects.Interaction.functional h l r

theorem bind_runs {program : Interaction α} {next : α → Interaction β}
    {before mid after : σ} {left right : List Event} {value : α} {result : β}
    (h : Runs allows program before left value mid)
    (k : Runs allows (next value) mid right result after) :
    Runs allows (program.bind next) before (left ++ right) result after :=
  Proofs.Formats.Sqlite.DateTime.Effects.Interaction.bind_runs h k

theorem runs_bind {program : Interaction α} {next : α → Interaction β}
    {before after : σ} {trace : List Event} {result : β}
    (h : Runs allows (program.bind next) before trace result after) :
    ∃ left right value mid, trace = left ++ right ∧
      Runs allows program before left value mid ∧ Runs allows (next value) mid right result after :=
  Proofs.Formats.Sqlite.DateTime.Effects.Interaction.runs_bind h

theorem no_first_reply {request : Request} {resume : request.Reply → Interaction α}
    {before after : σ} {trace : List Event} {result : α}
    (missing : ∀ reply next, ¬allows before request reply next) :
    ¬ Runs allows (.ask request resume) before trace result after :=
  Proofs.Formats.Sqlite.DateTime.Effects.Interaction.no_first_reply missing

theorem bounded_mono {weight : Request → Nat} {program : Interaction α} {small large : Nat}
    (h : Bounded weight small program) (le : small ≤ large) : Bounded weight large program :=
  Proofs.Formats.Sqlite.DateTime.Effects.Interaction.bounded_mono h le

theorem bounded_bind {weight : Request → Nat} {program : Interaction α}
    {next : α → Interaction β} {left right : Nat}
    (h : Bounded weight left program) (k : ∀ x, Bounded weight right (next x)) :
    Bounded weight (left + right) (program.bind next) :=
  Proofs.Formats.Sqlite.DateTime.Effects.Interaction.bounded_bind h k

theorem trace_weight {weight : Request → Nat} {program : Interaction α} {bound : Nat}
    {before after : σ} {trace : List Event} {result : α}
    (h : Runs allows program before trace result after) (b : Bounded weight bound program) :
    (trace.map fun event => weight event.request).sum ≤ bound :=
  Proofs.Formats.Sqlite.DateTime.Effects.Interaction.trace_weight h b

end Silmaril.Formats.Sqlite.DateTime.Effects.Interaction
