module

public import Silmaril.Formats.Dasl.Query.Simp

public section

namespace Silmaril.Formats.Dasl.Query

attribute [dasl_query] field?_dict field?_missing index?_list index?_out_of_bounds
attribute [dasl_query] lookup_nil lookup_cons follow_nil follow_cons
attribute [dasl_query] Option.bind_some Option.bind_none

@[dasl_query] theorem lookup_step {value : Value} {step : Step} {path : Path} {child result : Value}
    (edge : step? value step = some child) (tail : lookup child path = some result) :
    lookup value (step :: path) = some result := by
  simp [lookup_cons, edge, tail]

@[dasl_query] theorem lookup_missing {value : Value} {step : Step} {path : Path}
    (edge : step? value step = none) : lookup value (step :: path) = none := by
  simp [lookup_cons, edge]

@[dasl_query] theorem follow_step {α : Type} [Accessor α] {value child : α} {step : Step} {path : Path}
    {result : α} (edge : Accessor.step value step = some child)
    (tail : follow child path = some result) : follow value (step :: path) = some result := by
  simp [follow_cons, edge, tail]

@[dasl_query] theorem follow_missing {α : Type} [Accessor α] {value : α} {step : Step} {path : Path}
    (edge : Accessor.step value step = none) : follow value (step :: path) = none := by
  simp [follow_cons, edge]

@[dasl_query] theorem QueryPlan.run_path_eq_lookup (value : Value) (path : Path) :
    (QueryOps.path path).run value = lookup value path := rfl

@[dasl_query] theorem QueryPlan.run_followPath_eq_follow {α : Type} [Accessor α]
    (value : α) (path : Path) :
    (QueryOps.followPath path).run value = follow value path := rfl

@[dasl_query] theorem QueryPlan.run_compose_eq {α β γ : Type} (first : QueryPlan α β) (second : QueryPlan β γ)
    (input : α) : (QueryOps.compose first second).run input = (first.run input).bind second.run := rfl

theorem QueryPlan.congr {α β : Type} (query : QueryPlan α β) {left right : α} (same : left = right) :
    query.run left = query.run right := congrArg query.run same

theorem QueryPlan.mapEach_run {value : Value} {query : QueryPlan Value Value} :
    (QueryOps.mapEach query).run value = (children value).mapM query.run := rfl

end Silmaril.Formats.Dasl.Query

end
