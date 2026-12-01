module

public import Silmaril.Machine.DriverBag.Inlining.Defs

namespace Silmaril.Machine.DriverBag.Inlining.Proofs

open Silmaril.Semantics.TrackA.Interaction (Signature)

variable {Site A B World Event : Type} {Actions Base S : Signature.{0, 0}}

public theorem call_runs {env : Behavior S World Event} {q : S.Request}
    {next : S.Response q → DriverBag.Program S A} {w log a final} :
    DriverBag.Program.Runs env (.call q next) w log a final ↔
      ∃ batch tail reply mid, env.returns q w batch reply mid ∧
        (next reply).Runs env mid tail a final ∧ log = batch ++ tail := by
  constructor
  · intro run
    cases run with
    | call invoke rest => exact ⟨_, _, _, _, invoke, rest, rfl⟩
  · rintro ⟨_, _, _, _, invoke, rest, rfl⟩
    exact .call invoke rest

public theorem call_total {env : Behavior S World Event} {q : S.Request}
    {next : S.Response q → DriverBag.Program S A} {w} :
    DriverBag.Program.Total env (.call q next) w ↔
      env.total q w ∧ ∀ batch reply mid, env.returns q w batch reply mid → (next reply).Total env mid := by
  constructor
  · intro total
    cases total with
    | call ready rest => exact ⟨ready, fun _ _ _ => rest⟩
  · exact fun ⟨ready, rest⟩ => .call ready (rest _ _ _)

variable {bind : Bindings Site Actions Base} {env : Behavior Base World Event}
variable {mark : Mark Site Actions Event} {next : A → DriverBag.Program (Linked Site Actions Base) B}

public theorem splice_runs {body : DriverBag.Program Base A} {w log b final} :
    (Program.splice body next).Runs (bind.linked env mark) w log b final ↔
      ∃ batch tail a mid, body.Runs env w batch a mid ∧
        (next a).Runs (bind.linked env mark) mid tail b final ∧ log = batch ++ tail := by
  induction body generalizing w log b final with
  | ret a =>
    constructor
    · exact fun run => ⟨[], log, a, w, .ret, run, rfl⟩
    · rintro ⟨_, _, _, _, run, rest, rfl⟩
      cases run
      exact rest
  | call q k ih =>
    rw [Program.splice, call_runs]
    constructor
    · rintro ⟨batch, _, reply, _, invoke, rest, rfl⟩
      obtain ⟨inside, tail, a, mid, bodyRun, contRun, eq⟩ := (ih reply).mp rest
      exact ⟨batch ++ inside, tail, a, mid, .call invoke bodyRun, contRun,
        by rw [eq, List.append_assoc]⟩
    · rintro ⟨_, tail, a, mid, run, rest, rfl⟩
      cases run with
      | call invoke bodyRun =>
        exact ⟨_, _, _, _, invoke, (ih _).mpr ⟨_, tail, a, mid, bodyRun, rest, rfl⟩,
          List.append_assoc ..⟩

public theorem splice_total {body : DriverBag.Program Base A} {w} :
    (Program.splice body next).Total (bind.linked env mark) w ↔
      body.Total env w ∧ ∀ batch a mid, body.Runs env w batch a mid → (next a).Total (bind.linked env mark) mid := by
  induction body generalizing w with
  | ret a =>
    constructor
    · intro total
      refine ⟨.ret, ?_⟩
      intro _ _ _ run
      cases run
      exact total
    · exact fun h => h.2 [] a w .ret
  | call q k ih =>
    rw [Program.splice, call_total]
    constructor
    · rintro ⟨ready, rest⟩
      refine ⟨.call ready (fun invoke => ((ih _).mp (rest _ _ _ invoke)).1), ?_⟩
      intro _ _ _ run
      cases run with
      | call invoke bodyRun => exact ((ih _).mp (rest _ _ _ invoke)).2 _ _ _ bodyRun
    · rintro ⟨total, rest⟩
      cases total with
      | call ready inside =>
        exact ⟨ready, fun _ reply _ invoke => (ih reply).mpr
          ⟨inside invoke, fun _ _ _ run => rest _ _ _ (.call invoke run)⟩⟩

end Silmaril.Machine.DriverBag.Inlining.Proofs
