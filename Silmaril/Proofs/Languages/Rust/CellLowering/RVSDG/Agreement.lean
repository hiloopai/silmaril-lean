module

public import Silmaril.Languages.Rust.CellLowering.RVSDG.Defs
import Silmaril.Languages.Rust.CellLowering.Thms
import Silmaril.SSA.RVSDG.ActionScript.Imports.Thms

public section

namespace Silmaril.Proofs.Languages.Rust.CellLowering.RVSDG

open Silmaril.Languages.Rust Silmaril.Languages.Rust.CellLowering
open Silmaril.Languages.Rust.PaperImports.RustBelt (adapter)
open Silmaril.Semantics.Rust
open Silmaril.SSA.RVSDG.ActionScript.Imports (replay Adapter.run_eq_replay)

private theorem call_step {host : Host} {linkage : Linkage} (agreement : host.Agrees linkage)
    {locals : Locals} {expr : Expr} {call : LocatedCall}
    (checked : Call linkage locals expr call) (state : RustBelt.State) :
    host state call.binding.name call.args = RustBelt.step state call.action := by
  cases checked with
  | direct _ resolved _ typed => exact agreement state resolved typed

private theorem cons_replay {host : Host} {linkage : Linkage} (agreement : host.Agrees linkage)
    {locals : Locals} {expr : Expr} {call : LocatedCall}
    (checked : Call linkage locals expr call) {calls : Plan}
    (rest : ∀ state, calls.runHostObserved host state = replay RustBelt.step state calls.actions)
    (state : RustBelt.State) :
    Plan.runHostObserved (call :: calls) host state =
      replay RustBelt.step state (Plan.actions (call :: calls)) := by
  simp only [Plan.runHostObserved, Plan.actions, List.map_cons, replay,
    call_step agreement checked]
  cases RustBelt.step state call.action with
  | error _ => rfl
  | ok output =>
    obtain ⟨next, observation⟩ := output
    exact congrArg (fun result : GraphResult => (observation :: result.1, result.2)) (rest next)

private theorem body_replay {host : Host} {linkage : Linkage} (agreement : host.Agrees linkage)
    {locals : Locals} {result : ValueType} {stmts : List Stmt}
    {tail : Option Expr} {plan : Plan} (checked : Body linkage locals result stmts tail plan) :
    ∀ state, plan.runHostObserved host state = replay RustBelt.step state plan.actions := by
  induction checked with
  | tail checked =>
    cases checked with
    | absent | unit => intro state; rfl
    | call checked _ => exact cons_replay agreement checked (fun _ => rfl)
  | empty _ ih => exact ih
  | call checked _ ih => exact cons_replay agreement checked ih

private theorem graph_replay (plan : Plan) (state : RustBelt.State) :
    plan.runGraph (plan.graphInput state) = replay RustBelt.step state plan.actions :=
  adapter.run_eq_replay state plan.actions

theorem runGraph_eq_runHostObserved {host : Host} {linkage : Linkage}
    (agreement : host.Agrees linkage) {entry : FnItem} {inputs : List Value} {plan : Plan}
    (lowered : Lowers linkage entry inputs plan) (state : RustBelt.State)
    (input : plan.GraphInput) (related : input = plan.graphInput state) :
    plan.runGraph input = plan.runHostObserved host state := by
  cases lowered with
  | body _ checked => rw [related, graph_replay, body_replay agreement checked state]

private theorem replay_toHostResult (state : RustBelt.State) (actions : List RustBelt.Action) :
    GraphResult.toHostResult (replay RustBelt.step state actions) = RustBelt.run state actions := by
  induction actions generalizing state with
  | nil => rfl
  | cons action rest ih =>
    cases h : RustBelt.step state action with
    | error fault => simp [replay, RustBelt.run, h, GraphResult.toHostResult, Except.map]
    | ok output =>
      obtain ⟨next, observation⟩ := output
      have rest_eq := ih next
      cases hr : replay RustBelt.step next rest with
      | mk observations outcome =>
        cases outcome <;>
          simp only [replay, RustBelt.run, h, hr, GraphResult.toHostResult, Except.map] at rest_eq ⊢ <;>
          rw [← rest_eq]

theorem runGraph_eq_runHost {host : Host} {linkage : Linkage}
    (agreement : host.Agrees linkage) {entry : FnItem} {inputs : List Value} {plan : Plan}
    (lowered : Lowers linkage entry inputs plan) (state : RustBelt.State)
    (input : plan.GraphInput) (related : input = plan.graphInput state) :
    (plan.runGraph input).toHostResult = Plan.runHost host state plan := by
  rw [related, graph_replay, replay_toHostResult, runHost_eq_replay agreement lowered state]
  rfl

end Silmaril.Proofs.Languages.Rust.CellLowering.RVSDG
