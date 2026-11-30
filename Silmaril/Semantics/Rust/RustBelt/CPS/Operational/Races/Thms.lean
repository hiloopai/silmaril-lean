module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Races.Defs
public import Iris.ProgramLogic.Adequacy

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Races.Readiness
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Races.Scheduler

/-!
The [readiness lemmas](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lang/races.v#L74-188)
use the [head rules and context items of frozen `lang.v`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lang/lang.v#L113-150).
The [scheduler argument and adequacy corollary](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lang/races.v#L190-306)
use all-schedule safety. Closure and finite heap support are independent operational invariants.
-/

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS

open Operational (Access AccessKind Location Order)
open Iris.ProgramLogic

/-- A poised access has all its operands evaluated. If its surrounding thread can
step, the access head can step, even when the access was classified in an earlier heap. -/
theorem next_access_head_reducible_ctx {e : Expr} {heap accessHeap : Heap} {a : Access}
    {l : Location} {context : Context} (access : NextAccessHead e accessHeap a l)
    (red : PrimStep.Reducible (context.fill e, heap)) : HeadReducible e heap :=
  Proofs.Semantics.Rust.RustBelt.CPS.Races.next_access_head_reducible_ctx access red

/-- The access guard uses both reducibility and exclusion of every fault outcome. -/
theorem next_access_head_reducible_state {e : Expr} {heap : Heap} {a : Access} {l : Location}
    (access : NextAccessHead e heap a l) (red : HeadReducible e heap)
    (avoids : HeadReducesWithoutFault e heap) :
    ∃ cell, heap l = some cell ∧ AccessAllowsLock a cell.lock :=
  Proofs.Semantics.Rust.RustBelt.CPS.Races.next_access_head_reducible_state access red avoids

theorem next_access_head_na1_step {e result : Expr} {heap next : Heap} {children : List Expr}
    {kind : AccessKind} {l : Location} (access : NextAccessHead e heap (kind, .na1) l)
    (step : HeadStep e heap result next children) : NextAccessHead result next (kind, .na2) l :=
  Proofs.Semantics.Rust.RustBelt.CPS.Races.next_access_head_na1_step access step

theorem next_access_head_na1_concurrent_step {e result other : Expr} {heap next : Heap}
    {children : List Expr} {kind : AccessKind} {a : Access} {l : Location}
    (access : NextAccessHead e heap (kind, .na1) l)
    (step : HeadStep e heap result next children) (rival : NextAccessHead other heap a l) :
    NextAccessHead other next a l :=
  Proofs.Semantics.Rust.RustBelt.CPS.Races.next_access_head_na1_concurrent_step access step rival

/-- Free removes the cell used by any originally poised rival at that location. -/
theorem next_access_head_free_concurrent_step {e result other : Expr} {heap next : Heap}
    {children : List Expr} {order : Order} {a : Access} {l : Location}
    (access : NextAccessHead e heap (.free, order) l)
    (step : HeadStep e heap result next children) (rival : NextAccessHead other heap a l) :
    ¬ HeadReducible other next :=
  Proofs.Semantics.Rust.RustBelt.CPS.Races.next_access_head_free_concurrent_step access step rival

theorem safe_not_reduce_to_stuck {threads : List Expr} {heap : Heap} {e : Expr}
    {context : Context} (safe : Safe (threads, heap)) (mem : context.fill e ∈ threads) :
    HeadReducesWithoutFault e heap :=
  Proofs.Semantics.Rust.RustBelt.CPS.Races.safe_not_reduce_to_stuck safe mem

theorem safe_step_not_reduce_to_stuck {threads : List Expr} {heap next : Heap}
    {e result : Expr} {children : List Expr} {context : Context}
    (safe : Safe (threads, heap)) (mem : context.fill e ∈ threads)
    (step : HeadStep e heap result next children) : HeadReducesWithoutFault result next :=
  Proofs.Semantics.Rust.RustBelt.CPS.Races.safe_step_not_reduce_to_stuck safe mem step

theorem safe_nonracing {threads : List Expr} {heap : Heap} (safe : Safe (threads, heap)) :
    NonracingThreadpool threads heap :=
  Proofs.Semantics.Rust.RustBelt.CPS.Races.safe_nonracing safe

theorem safe_reachable_nonracing {initial reached : Config} (safe : Safe initial)
    (reach : Reaches initial reached) : NonracingThreadpool reached.1 reached.2 :=
  Proofs.Semantics.Rust.RustBelt.CPS.Races.safe_reachable_nonracing safe reach

/-- Iris operational adequacy supplies the singleton pool's all-schedule safety. -/
theorem adequate_nonracing {e : Expr} {heap : Heap} {post : Value → Heap → Prop}
    (adequacy : Iris.ProgramLogic.adequate .NotStuck e heap post)
    {reached : Config} (reach : Reaches ([e], heap) reached) :
    NonracingThreadpool reached.1 reached.2 :=
  Proofs.Semantics.Rust.RustBelt.CPS.Races.adequate_nonracing adequacy reach

end Silmaril.Semantics.Rust.RustBelt.CPS
