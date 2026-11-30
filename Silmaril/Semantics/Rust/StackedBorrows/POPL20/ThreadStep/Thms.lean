module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.ThreadStep.Defs
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.ThreadStep

public section

namespace Silmaril.Semantics.Rust.StackedBorrows.POPL20

theorem Context.hole_wf {ctx : Context} {hole : Expr} {scope : List String} {nextTag : Nat}
    (wf : (ctx.plug hole).Wf scope nextTag) : hole.Wf scope nextTag :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.context_hole_wf wf

/-- Keep the frame operands and the scope, widening the tag bound when replacing the hole. -/
theorem Context.replug_wf {ctx : Context} {hole replacement : Expr} {scope : List String}
    {nextTag nextTag' : Nat} (le : nextTag ≤ nextTag') (wf : (ctx.plug hole).Wf scope nextTag)
    (replacementWf : replacement.Wf scope nextTag') : (ctx.plug replacement).Wf scope nextTag' :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.context_replug_wf le wf replacementWf

theorem PrimStep.preserves_state_wf {fns : FunctionEnv} {before after : State} {src dst : Expr}
    {events : List ExprEvent} {spawned : List Expr}
    (step : PrimStep fns src before events dst after spawned) (wf : before.Wf) : after.Wf :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.prim_preserves_state_wf step wf

theorem PrimStep.preserves_wf {fns : FunctionEnv} {before after : State} {src dst : Expr}
    {events : List ExprEvent} {spawned : List Expr} {scope : List String}
    (step : PrimStep fns src before events dst after spawned) (stateWf : before.Wf)
    (exprWf : src.Wf scope before.nextTag) (functionsWf : fns.Wf before.nextTag) :
    after.Wf ∧ dst.Wf scope after.nextTag ∧ fns.Wf after.nextTag :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.prim_preserves_wf step stateWf exprWf functionsWf

/-- State-only preservation as in the frozen
[`tstep_wf`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/lang/steps_wf.v#L968). -/
theorem ThreadStep.preserves_state_wf {fns : FunctionEnv} {before after : ThreadConfig}
    (step : ThreadStep fns before after) (wf : before.2.Wf) : after.2.Wf :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.thread_preserves_state_wf step wf

theorem ThreadStep.preserves_wf {fns : FunctionEnv} {before after : ThreadConfig}
    (step : ThreadStep fns before after) {scope : List String}
    (wf : before.Wf fns scope) : after.Wf fns scope :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.thread_preserves_wf step wf

/-- The state invariant of the frozen
[`tstep_rtc_wf`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/lang/steps_wf.v#L971). -/
theorem ThreadStep.RTC.preserves_state_wf {fns : FunctionEnv} {before after : ThreadConfig}
    (steps : ThreadStep.RTC fns before after) (wf : before.2.Wf) : after.2.Wf :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.thread_rtc_preserves_state_wf steps wf

theorem ThreadStep.RTC.preserves_wf {fns : FunctionEnv} {before after : ThreadConfig}
    {scope : List String} (steps : ThreadStep.RTC fns before after) (wf : before.Wf fns scope) :
    after.Wf fns scope :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.thread_rtc_preserves_wf steps wf

/-- The state invariant of the frozen
[`tstep_tc_wf`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/lang/steps_wf.v#L977). -/
theorem ThreadStep.TC.preserves_state_wf {fns : FunctionEnv} {before after : ThreadConfig}
    (steps : ThreadStep.TC fns before after) (wf : before.2.Wf) : after.2.Wf :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.thread_tc_preserves_state_wf steps wf

theorem ThreadStep.TC.preserves_wf {fns : FunctionEnv} {before after : ThreadConfig}
    {scope : List String} (steps : ThreadStep.TC fns before after) (wf : before.Wf fns scope) :
    after.Wf fns scope :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.thread_tc_preserves_wf steps wf

end Silmaril.Semantics.Rust.StackedBorrows.POPL20
