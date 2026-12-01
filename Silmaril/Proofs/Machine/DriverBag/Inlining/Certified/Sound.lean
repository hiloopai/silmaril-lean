module

public import Silmaril.Machine.DriverBag.Inlining.Certified.Defs

namespace Silmaril.Machine.DriverBag.InliningProofs

open Silmaril.Semantics.TrackA.Interaction (Signature)

variable {Exports Actions Residual Imports : Signature.{0, 0}}
variable {Group World Event Private A B : Type}
variable {provider : ActionProvider Actions Residual Group World Event}

private theorem runs_call {env : Behavior Imports World Event} {q : Imports.Request}
    {next : Imports.Response q → Program Imports A} {w log a final} :
    Program.Runs env (.call q next) w log a final ↔
      ∃ batch tail reply mid, log = batch ++ tail ∧ env.returns q w batch reply mid ∧
        (next reply).Runs env mid tail a final := by
  constructor
  · intro run
    cases run with | call invoke rest => exact ⟨_, _, _, _, rfl, invoke, rest⟩
  · rintro ⟨_, _, _, _, rfl, invoke, rest⟩
    exact .call invoke rest

private theorem total_call {env : Behavior Imports World Event} {q : Imports.Request}
    {next : Imports.Response q → Program Imports A} {w} :
    Program.Total env (.call q next) w ↔ env.total q w ∧
      ∀ batch reply mid, env.returns q w batch reply mid → (next reply).Total env mid := by
  constructor
  · intro total
    cases total with | call ready rest => exact ⟨ready, fun _ _ _ => rest⟩
  · exact fun ⟨ready, rest⟩ => .call ready (rest _ _ _)

public theorem splice_runs {p : Program Residual A}
    {next : A → Program (LinkedImports Actions Residual) B} {w log b final} :
    (p.spliceResidual next).Runs provider.link w log b final ↔
      ∃ batch tail a mid, log = batch ++ tail ∧
        p.Runs provider.residual w batch a mid ∧ (next a).Runs provider.link mid tail b final := by
  induction p generalizing w log with
  | ret a =>
    constructor
    · exact fun run => ⟨[], _, a, w, rfl, .ret, run⟩
    · rintro ⟨_, _, _, _, rfl, run, rest⟩
      cases run
      exact rest
  | call q k ih =>
    rw [Program.spliceResidual, runs_call]
    constructor
    · rintro ⟨first, _, reply, mid, rfl, invoke, rest⟩
      obtain ⟨batch, tail, a, last, rfl, run, done⟩ := (ih reply).mp rest
      exact ⟨first ++ batch, tail, a, last, (List.append_assoc ..).symm, .call invoke run, done⟩
    · rintro ⟨_, tail, a, last, rfl, run, done⟩
      obtain ⟨first, batch, reply, mid, rfl, invoke, rest⟩ := runs_call.mp run
      exact ⟨first, batch ++ tail, reply, mid, List.append_assoc .., invoke,
        (ih reply).mpr ⟨batch, tail, a, last, rfl, rest, done⟩⟩

public theorem splice_total {p : Program Residual A}
    {next : A → Program (LinkedImports Actions Residual) B} {w} :
    (p.spliceResidual next).Total provider.link w ↔ p.Total provider.residual w ∧
      ∀ batch a mid, p.Runs provider.residual w batch a mid → (next a).Total provider.link mid := by
  induction p generalizing w with
  | ret a =>
    constructor
    · intro total
      refine ⟨.ret, ?_⟩
      intro _ _ _ run
      cases run
      exact total
    · exact fun ⟨_, rest⟩ => rest [] a w .ret
  | call q k ih =>
    rw [Program.spliceResidual, total_call, total_call (env := provider.residual)]
    constructor
    · intro ⟨ready, rest⟩
      refine ⟨⟨ready, fun batch reply mid invoke => ((ih reply).mp (rest batch reply mid invoke)).1⟩, ?_⟩
      intro batch a last run
      obtain ⟨first, tail, reply, mid, _, invoke, done⟩ := runs_call.mp run
      exact ((ih reply).mp (rest first reply mid invoke)).2 tail a last done
    · rintro ⟨⟨ready, rest⟩, done⟩
      refine ⟨ready, fun batch reply mid invoke => (ih reply).mpr ⟨rest batch reply mid invoke, ?_⟩⟩
      intro tail a last run
      exact done (batch ++ tail) a last (.call invoke run)

public theorem inline_runs (plan : provider.Plan) {p : Program (LinkedImports Actions Residual) A}
    {w log a final} :
    (provider.inlineProgram plan p).Runs provider.link w log a final ↔
      p.Runs provider.link w log a final := by
  induction p generalizing w log with
  | ret => rw [ActionProvider.inlineProgram]
  | call q k ih =>
    cases q with
    | inl q =>
      rw [ActionProvider.inlineProgram, runs_call (next := k)]
      by_cases selected : provider.group q ∈ plan.val
      · simp only [ite_eq_left selected, splice_runs]
        have certified := (plan.property.1 (provider.group q) selected).returns q rfl
        constructor
        · rintro ⟨batch, tail, reply, mid, rfl, invoke, rest⟩
          exact ⟨batch, tail, reply, mid, rfl, (certified ..).mp invoke, (ih reply).mp rest⟩
        · rintro ⟨batch, tail, reply, mid, rfl, invoke, rest⟩
          exact ⟨batch, tail, reply, mid, rfl, (certified ..).mpr invoke, (ih reply).mpr rest⟩
      · simp only [ite_eq_right selected, runs_call, ih]
    | inr q => simp only [ActionProvider.inlineProgram, runs_call, ih]

public theorem inline_total (plan : provider.Plan) {p : Program (LinkedImports Actions Residual) A}
    {w} : (provider.inlineProgram plan p).Total provider.link w ↔ p.Total provider.link w := by
  induction p generalizing w with
  | ret => rw [ActionProvider.inlineProgram]
  | call q k ih =>
    cases q with
    | inl q =>
      rw [ActionProvider.inlineProgram, total_call (next := k)]
      by_cases selected : provider.group q ∈ plan.val
      · simp only [ite_eq_left selected, splice_total]
        have certified := plan.property.1 (provider.group q) selected
        have returns := certified.returns q rfl
        have total := certified.total q rfl w
        constructor
        · exact fun ⟨ready, rest⟩ => ⟨total.mp ready, fun batch reply mid invoke =>
            (ih reply).mp (rest batch reply mid ((returns ..).mpr invoke))⟩
        · exact fun ⟨ready, rest⟩ => ⟨total.mpr ready, fun batch reply mid invoke =>
            (ih reply).mpr (rest batch reply mid ((returns ..).mp invoke))⟩
      · simp only [ite_eq_right selected, total_call, ih]
    | inr q => simp only [ActionProvider.inlineProgram, total_call, ih]

public theorem inline_refines {source target : ProgramBag Exports (LinkedImports Actions Residual) Private}
    {plan : provider.Plan} (h : provider.Inlines source plan target) :
    Refines (target.behavior provider.link) (source.behavior provider.link) Eq := by
  change target = provider.inline plan source at h
  subst target
  constructor
  · intro q s t log result final h run
    subst t
    exact ⟨final, (inline_runs plan).mp run, rfl⟩
  · intro q s t h total
    subst t
    exact (inline_total plan).mpr total

private theorem inline_splice (plan : provider.Plan) (code : Program Residual B)
    (next : B → Program (LinkedImports Actions Residual) A) :
    provider.inlineProgram plan (code.spliceResidual next) =
      code.spliceResidual (fun reply => provider.inlineProgram plan (next reply)) := by
  induction code with
  | ret => rfl
  | call q _ ih =>
    simp only [Program.spliceResidual, ActionProvider.inlineProgram]
    exact congrArg (Program.call (Sum.inr q)) (funext fun reply => ih reply)

private theorem inlineProgram_sup (left right : provider.Plan) (p : Program (LinkedImports Actions Residual) A) :
    provider.inlineProgram right (provider.inlineProgram left p) = provider.inlineProgram (left ⊔ right) p := by
  induction p with
  | ret => rfl
  | call q k ih =>
    have next : (fun reply => provider.inlineProgram right (provider.inlineProgram left (k reply))) =
        fun reply => provider.inlineProgram (left ⊔ right) (k reply) := funext ih
    cases q with
    | inl q =>
      by_cases hl : provider.group q ∈ left.val
      · have hj : provider.group q ∈ (left ⊔ right).val := Or.inl hl
        simp only [ActionProvider.inlineProgram.eq_2, ite_eq_left hl, ite_eq_left hj, inline_splice]
        exact congrArg (fun k => (provider.body q).spliceResidual k) (funext fun reply => ih reply)
      · by_cases hr : provider.group q ∈ right.val
        · have hj : provider.group q ∈ (left ⊔ right).val := Or.inr hr
          simp only [ActionProvider.inlineProgram.eq_2, ite_eq_right hl, ite_eq_left hr, ite_eq_left hj]
          exact congrArg (fun k => (provider.body q).spliceResidual k) (funext fun reply => ih reply)
        · have hj : provider.group q ∉ (left ⊔ right).val := fun h => h.elim hl hr
          simp only [ActionProvider.inlineProgram.eq_2, ite_eq_right hl, ite_eq_right hr, ite_eq_right hj, next]
    | inr q => simp only [ActionProvider.inlineProgram.eq_3, next]

public theorem inline_sup (left right : provider.Plan)
    (source : ProgramBag Exports (LinkedImports Actions Residual) Private) :
    provider.inline right (provider.inline left source) = provider.inline (left ⊔ right) source :=
  congrArg ProgramBag.mk (funext fun q => funext fun s => inlineProgram_sup left right (source.body q s))

end Silmaril.Machine.DriverBag.InliningProofs
