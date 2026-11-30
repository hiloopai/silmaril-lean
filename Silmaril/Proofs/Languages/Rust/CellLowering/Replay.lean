module

public import Silmaril.Languages.Rust.CellLowering.Defs

public section

namespace Silmaril.Proofs.Languages.Rust.CellLowering

open Silmaril.Languages.Rust Silmaril.Languages.Rust.CellLowering
open Silmaril.Semantics.Rust

theorem action_has_signature {primitive : Primitive} {args : List Value}
    {action : RustBelt.Action} (typed : primitive.action args = some action) :
    args.map Value.sort = primitive.signature.params := by
  fun_cases Primitive.action primitive args <;> simp_all [Primitive.action, Primitive.signature, Value.sort]

private theorem cons_replay {host : Host} {linkage : Linkage}
    (agreement : host.Agrees linkage) {locals : Locals}
    {expr : Expr} {call : LocatedCall}
    (checked : Call linkage locals expr call) {calls : Plan}
    (rest : ∀ state, Plan.runHost host state calls = calls.replay state)
    (state : RustBelt.State) :
    Plan.runHost host state (call :: calls) = Plan.replay (call :: calls) state := by
  cases checked with
  | @direct _ _ _ _ action _ resolved _ typed =>
    simp only [Plan.runHost, Plan.replay, Plan.actions, List.map_cons, RustBelt.run]
    rw [agreement state resolved typed]
    cases RustBelt.step state action with
    | error fault => rfl
    | ok output =>
      obtain ⟨next, observation⟩ := output
      simp only [Bind.bind, Except.bind]
      rw [rest next]
      unfold Plan.replay Plan.actions
      cases RustBelt.run next (calls.map LocatedCall.action) with
      | error fault => rfl
      | ok output => cases output; rfl

private theorem body_replay {host : Host} {linkage : Linkage} (agreement : host.Agrees linkage)
    {locals : Locals} {result : ValueType} {stmts : List Stmt}
    {tail : Option Expr} {plan : Plan}
    (checked : Body linkage locals result stmts tail plan) :
    ∀ state, Plan.runHost host state plan = plan.replay state := by
  induction checked with
  | tail checked =>
    cases checked with
    | absent | unit => intro state; rfl
    | call checked _ => exact cons_replay agreement checked (fun _ => rfl)
  | empty _ ih => exact ih
  | call checked _ ih => exact cons_replay agreement checked ih

theorem runHost_eq_replay {host : Host} {linkage : Linkage} (agreement : host.Agrees linkage)
    {entry : FnItem} {inputs : List Value} {plan : Plan}
    (lowered : Lowers linkage entry inputs plan) (state : RustBelt.State) :
    Plan.runHost host state plan = plan.replay state := by
  cases lowered with
  | body _ checked => exact body_replay agreement checked state

end Silmaril.Proofs.Languages.Rust.CellLowering
