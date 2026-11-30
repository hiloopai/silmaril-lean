module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.ThreadStep.Defs
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.ExpressionHead.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20

open Silmaril.Semantics.Rust.StackedBorrows.POPL20

private theorem listValid_append {scope : List String} {tagOk : Tag → Prop}
    (left right : List Expr) :
    Expr.listValid scope tagOk (left ++ right) ↔
      Expr.listValid scope tagOk left ∧ Expr.listValid scope tagOk right := by
  induction left with
  | nil => simp [Expr.listValid]
  | cons e es ih => simp only [List.cons_append, Expr.listValid, ih, and_assoc]

private theorem item_wf {item : ContextItem} {hole : Expr} {scope : List String} {nextTag : Nat}
    (wf : (item.plug hole).Wf scope nextTag) :
    hole.Wf scope nextTag ∧
      ∀ replacement : Expr, replacement.Wf scope nextTag → (item.plug replacement).Wf scope nextTag := by
  cases item <;>
    simp only [ContextItem.plug, Expr.Wf, Expr.Valid, listValid_append, Expr.listValid] at wf ⊢ <;>
    grind only

private theorem plug_wf {ctx : Context} {hole : Expr} {scope : List String} {nextTag : Nat}
    (wf : (ctx.plug hole).Wf scope nextTag) :
    hole.Wf scope nextTag ∧
      ∀ replacement : Expr, replacement.Wf scope nextTag → (ctx.plug replacement).Wf scope nextTag := by
  induction ctx generalizing hole with
  | nil => exact ⟨wf, fun _ newWf => newWf⟩
  | cons item rest ih =>
    obtain ⟨itemWf, replugRest⟩ := ih (hole := item.plug hole) wf
    obtain ⟨holeWf, replugItem⟩ := item_wf itemWf
    exact ⟨holeWf, fun replacement newWf => replugRest _ (replugItem replacement newWf)⟩

theorem context_hole_wf {ctx : Context} {hole : Expr} {scope : List String} {nextTag : Nat}
    (wf : (ctx.plug hole).Wf scope nextTag) : hole.Wf scope nextTag :=
  (plug_wf wf).1

theorem context_replug_wf {ctx : Context} {hole replacement : Expr} {scope : List String}
    {nextTag nextTag' : Nat} (le : nextTag ≤ nextTag') (wf : (ctx.plug hole).Wf scope nextTag)
    (replacementWf : replacement.Wf scope nextTag') : (ctx.plug replacement).Wf scope nextTag' :=
  (plug_wf (Expr.wf_mono le wf)).2 replacement replacementWf

theorem prim_preserves_state_wf {fns : FunctionEnv} {before after : State} {src dst : Expr}
    {events : List ExprEvent} {spawned : List Expr}
    (step : PrimStep fns src before events dst after spawned) (wf : before.Wf) : after.Wf := by
  cases step with
  | context _ head => exact head.preserves_state_wf wf

theorem prim_preserves_wf {fns : FunctionEnv} {before after : State} {src dst : Expr}
    {events : List ExprEvent} {spawned : List Expr} {scope : List String}
    (step : PrimStep fns src before events dst after spawned) (stateWf : before.Wf)
    (exprWf : src.Wf scope before.nextTag) (functionsWf : fns.Wf before.nextTag) :
    after.Wf ∧ dst.Wf scope after.nextTag ∧ fns.Wf after.nextTag := by
  cases step with
  | context _ head =>
    obtain ⟨stateWf', resultWf, functionsWf'⟩ :=
      head.preserves_wf stateWf (context_hole_wf exprWf) functionsWf
    exact ⟨stateWf', context_replug_wf head.nextTag_le exprWf resultWf, functionsWf'⟩

theorem thread_preserves_state_wf {fns : FunctionEnv} {before after : ThreadConfig}
    (step : ThreadStep fns before after) (wf : before.2.Wf) : after.2.Wf := by
  cases step with
  | step prim => exact prim_preserves_state_wf prim wf

theorem thread_preserves_wf {fns : FunctionEnv} {before after : ThreadConfig} {scope : List String}
    (step : ThreadStep fns before after) (wf : before.Wf fns scope) : after.Wf fns scope := by
  cases step with
  | step prim => exact prim_preserves_wf prim wf.1 wf.2.1 wf.2.2

theorem thread_rtc_preserves_state_wf {fns : FunctionEnv} {before after : ThreadConfig}
    (steps : ThreadStep.RTC fns before after) (wf : before.2.Wf) : after.2.Wf := by
  induction steps with
  | refl => exact wf
  | tail _ step ih => exact thread_preserves_state_wf step ih

theorem thread_rtc_preserves_wf {fns : FunctionEnv} {before after : ThreadConfig}
    {scope : List String} (steps : ThreadStep.RTC fns before after) (wf : before.Wf fns scope) :
    after.Wf fns scope := by
  induction steps with
  | refl => exact wf
  | tail _ step ih => exact thread_preserves_wf step ih

theorem thread_tc_preserves_state_wf {fns : FunctionEnv} {before after : ThreadConfig}
    (steps : ThreadStep.TC fns before after) (wf : before.2.Wf) : after.2.Wf := by
  induction steps with
  | single step => exact thread_preserves_state_wf step wf
  | tail _ step ih => exact thread_preserves_state_wf step ih

theorem thread_tc_preserves_wf {fns : FunctionEnv} {before after : ThreadConfig}
    {scope : List String} (steps : ThreadStep.TC fns before after) (wf : before.Wf fns scope) :
    after.Wf fns scope := by
  induction steps with
  | single step => exact thread_preserves_wf step wf
  | tail _ step ih => exact thread_preserves_wf step ih

end Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20
