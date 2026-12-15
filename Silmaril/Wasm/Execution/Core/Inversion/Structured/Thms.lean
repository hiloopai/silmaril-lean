module

public import Silmaril.Wasm.Execution.Core.Inversion.Structured.Defs
public import Silmaril.Wasm.Execution.Core.Inversion.Exits.Thms
public import Silmaril.Wasm.Abstract.HostCall.Defs
import Silmaril.Proofs.Wasm.Execution.Core.Inversion.Structured.Block
import Silmaril.Proofs.Wasm.Execution.Core.Inversion.Structured.Guard
import Silmaril.Proofs.Wasm.Execution.Core.Inversion.Structured.Sequence

/-! # Inverting finite Core runs through blocks and guards -/

public section
namespace Silmaril.Wasm.Execution.Core.Inversion.Structured

open Numerics Validation Abstract

variable {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H} {f : Frame}
  {bt : BlockType} {ps rs : List CValType} {args : List Val} {body cond yes no : Expr}
  {N : Nat} {dest : Config H} {m : Nat} {cont : Expr} {out : List Admin} {k : BitVec 32}

/-! ## Exact comparisons at any enclosing label exit -/

/-- Split or compose a parameterized block. The inner exit accounts for
branches consumed by the block and those propagated to its caller. -/
theorem block_iff (ht : f.module.blockType? bt = some (ps, rs)) (ha : args.length = ps.length)
    (exit : LabelExit m cont dest.code out) :
    Steps P host ⟨s, f, vals args ++ [.plain (.block bt body)]⟩ dest ↔
      ∃ b, Steps P host ⟨s, f, vals args ++ expression body⟩ ⟨dest.store, dest.frame, b⟩ ∧
        LabelExit rs.length [] b dest.code :=
  Proofs.Wasm.Execution.Core.Inversion.Structured.block_iff ht ha exit

/-- Zero selects the second arm. The block keeps exactly its arguments. -/
theorem if_iff (ht : f.module.blockType? bt = some (ps, rs)) (ha : args.length = ps.length)
    (exit : LabelExit m cont dest.code out) :
    Steps P host ⟨s, f, vals (args ++ [.i32 k]) ++ [.plain (.if_ bt yes no)]⟩ dest ↔
      ∃ b, Steps P host ⟨s, f, vals args ++ expression (if k = 0 then no else yes)⟩
        ⟨dest.store, dest.frame, b⟩ ∧ LabelExit rs.length [] b dest.code :=
  Proofs.Wasm.Execution.Core.Inversion.Structured.if_iff ht ha exit

/-- A single-i32 guard runs first. The selected arm uses the guard’s
resulting store and locals. No uniqueness is required. -/
theorem guard_iff (ht : f.module.blockType? bt = some ([], rs))
    (guard : Guard P host s f cond) (exit : LabelExit m cont dest.code out) :
    Steps P host ⟨s, f, expression (cond ++ [.if_ bt yes no])⟩ dest ↔
      ∃ (t : Store H) (g : Frame) (k : BitVec 32) (b : List Admin),
        Steps P host ⟨s, f, expression cond⟩ ⟨t, g, vals [.i32 k]⟩ ∧
        Steps P host ⟨t, g, expression (if k = 0 then no else yes)⟩
          ⟨dest.store, dest.frame, b⟩ ∧ LabelExit rs.length [] b dest.code :=
  Proofs.Wasm.Execution.Core.Inversion.Structured.guard_iff ht guard exit

/-! ## Strictly shorter subruns for induction -/

theorem block_stepsN (ht : f.module.blockType? bt = some (ps, rs)) (ha : args.length = ps.length)
    (exit : LabelExit m cont dest.code out)
    (run : StepsN P host N ⟨s, f, vals args ++ [.plain (.block bt body)]⟩ dest) :
    ∃ (b : List Admin) (i : Nat), i < N ∧
      StepsN P host i ⟨s, f, vals args ++ expression body⟩ ⟨dest.store, dest.frame, b⟩ ∧
      LabelExit rs.length [] b dest.code :=
  Proofs.Wasm.Execution.Core.Inversion.Structured.block_stepsN ht ha exit run

theorem if_stepsN (ht : f.module.blockType? bt = some (ps, rs)) (ha : args.length = ps.length)
    (exit : LabelExit m cont dest.code out)
    (run : StepsN P host N ⟨s, f, vals (args ++ [.i32 k]) ++ [.plain (.if_ bt yes no)]⟩ dest) :
    ∃ (b : List Admin) (i : Nat), i < N ∧
      StepsN P host i ⟨s, f, vals args ++ expression (if k = 0 then no else yes)⟩
        ⟨dest.store, dest.frame, b⟩ ∧ LabelExit rs.length [] b dest.code :=
  Proofs.Wasm.Execution.Core.Inversion.Structured.if_stepsN ht ha exit run

/-- The sum of the guard and arm step counts is strictly less than the whole. -/
theorem guard_stepsN (ht : f.module.blockType? bt = some ([], rs))
    (guard : Guard P host s f cond) (exit : LabelExit m cont dest.code out)
    (run : StepsN P host N ⟨s, f, expression (cond ++ [.if_ bt yes no])⟩ dest) :
    ∃ (t : Store H) (g : Frame) (k : BitVec 32) (b : List Admin) (i j : Nat), i + j < N ∧
      StepsN P host i ⟨s, f, expression cond⟩ ⟨t, g, vals [.i32 k]⟩ ∧
      StepsN P host j ⟨t, g, expression (if k = 0 then no else yes)⟩
        ⟨dest.store, dest.frame, b⟩ ∧ LabelExit rs.length [] b dest.code :=
  Proofs.Wasm.Execution.Core.Inversion.Structured.guard_stepsN ht guard exit run

/-- Split a values-producing prefix from an arbitrary suffix at a stopped endpoint. -/
theorem values_stepsN {pre rest : List Admin}
    (spec : AtRest P host ⟨s, f, pre⟩ (fun d => ∃ vs, d.code = vals vs))
    (done : ∀ c, ¬ Step P host dest c)
    (run : StepsN P host N ⟨s, f, pre ++ rest⟩ dest) :
    ∃ (t : Store H) (g : Frame) (vs : List Val) (i j : Nat), i + j ≤ N ∧
      StepsN P host i ⟨s, f, pre⟩ ⟨t, g, vals vs⟩ ∧
      StepsN P host j ⟨t, g, vals vs ++ rest⟩ dest :=
  Proofs.Wasm.Execution.Core.Inversion.Structured.values_stepsN spec done run

/-! ## Result-only endpoints -/

theorem block_result_iff (ht : f.module.blockType? bt = some (ps, rs))
    (ha : args.length = ps.length)
    (spec : ResultExits P host rs.length ⟨s, f, vals args ++ expression body⟩)
    {t : Store H} {g : Frame} {r : Result} :
    Steps P host ⟨s, f, vals args ++ [.plain (.block bt body)]⟩ ⟨t, g, r.toAdmin⟩ ↔
      Steps P host ⟨s, f, vals args ++ expression body⟩ ⟨t, g, r.toAdmin⟩ :=
  Proofs.Wasm.Execution.Core.Inversion.Structured.block_result_iff ht ha spec

theorem if_result_iff (ht : f.module.blockType? bt = some (ps, rs))
    (ha : args.length = ps.length)
    (spec : ResultExits P host rs.length
      ⟨s, f, vals args ++ expression (if k = 0 then no else yes)⟩)
    {t : Store H} {g : Frame} {r : Result} :
    Steps P host ⟨s, f, vals (args ++ [.i32 k]) ++ [.plain (.if_ bt yes no)]⟩ ⟨t, g, r.toAdmin⟩ ↔
      Steps P host ⟨s, f, vals args ++ expression (if k = 0 then no else yes)⟩ ⟨t, g, r.toAdmin⟩ :=
  Proofs.Wasm.Execution.Core.Inversion.Structured.if_result_iff ht ha spec

theorem guard_result_iff (ht : f.module.blockType? bt = some ([], rs))
    (guard : Guard P host s f cond)
    (arms : ∀ t g k, Steps P host ⟨s, f, expression cond⟩ ⟨t, g, vals [.i32 k]⟩ →
      ResultExits P host rs.length ⟨t, g, expression (if k = 0 then no else yes)⟩)
    {u : Store H} {F : Frame} {r : Result} :
    Steps P host ⟨s, f, expression (cond ++ [.if_ bt yes no])⟩ ⟨u, F, r.toAdmin⟩ ↔
      ∃ (t : Store H) (g : Frame) (k : BitVec 32),
        Steps P host ⟨s, f, expression cond⟩ ⟨t, g, vals [.i32 k]⟩ ∧
        Steps P host ⟨t, g, expression (if k = 0 then no else yes)⟩ ⟨u, F, r.toAdmin⟩ :=
  Proofs.Wasm.Execution.Core.Inversion.Structured.guard_result_iff ht guard arms

/-! ## Propagating endpoint classifications -/

/-- Every label exit is a stopped endpoint of the bare body. -/
theorem resultExits_of_atRest {src : Config H}
    (spec : AtRest P host src (fun d => ∃ r : Result, d.code = r.toAdmin)) :
    ResultExits P host m src :=
  Proofs.Wasm.Execution.Core.Inversion.Structured.resultExits_of_atRest spec

theorem block_atRest (ht : f.module.blockType? bt = some (ps, rs)) (ha : args.length = ps.length)
    {Q : Config H → Prop}
    (spec : AtRest P host ⟨s, f, vals args ++ expression body⟩
      (fun d => (∃ r : Result, d.code = r.toAdmin) ∧ Q d)) :
    AtRest P host ⟨s, f, vals args ++ [.plain (.block bt body)]⟩
      (fun d => (∃ r : Result, d.code = r.toAdmin) ∧ Q d) :=
  Proofs.Wasm.Execution.Core.Inversion.Structured.block_atRest ht ha spec

theorem if_atRest (ht : f.module.blockType? bt = some (ps, rs)) (ha : args.length = ps.length)
    {Q : Config H → Prop}
    (arm : AtRest P host ⟨s, f, vals args ++ expression (if k = 0 then no else yes)⟩
      (fun d => (∃ r : Result, d.code = r.toAdmin) ∧ Q d)) :
    AtRest P host ⟨s, f, vals (args ++ [.i32 k]) ++ [.plain (.if_ bt yes no)]⟩
      (fun d => (∃ r : Result, d.code = r.toAdmin) ∧ Q d) :=
  Proofs.Wasm.Execution.Core.Inversion.Structured.if_atRest ht ha arm

/-- Prove a result and any predicate on the final configuration from the
contracts of all reachable guard outcomes. Neither arm has to terminate. -/
theorem guard_atRest (ht : f.module.blockType? bt = some ([], rs))
    (guard : Guard P host s f cond) {Q : Config H → Prop}
    (arms : ∀ t g k, Steps P host ⟨s, f, expression cond⟩ ⟨t, g, vals [.i32 k]⟩ →
      AtRest P host ⟨t, g, expression (if k = 0 then no else yes)⟩
        (fun d => (∃ r : Result, d.code = r.toAdmin) ∧ Q d)) :
    AtRest P host ⟨s, f, expression (cond ++ [.if_ bt yes no])⟩
      (fun d => (∃ r : Result, d.code = r.toAdmin) ∧ Q d) :=
  Proofs.Wasm.Execution.Core.Inversion.Structured.guard_atRest ht guard arms

/-! ## With lower stack values and an arbitrary suffix -/

variable {vs : List Val} {rest : List Admin}

theorem block_seq_stepsN (ht : f.module.blockType? bt = some ([], rs))
    (spec : AtRest P host ⟨s, f, expression body⟩ (fun d => ∃ ws, d.code = vals ws))
    (done : ∀ c, ¬ Step P host dest c)
    (run : StepsN P host N ⟨s, f, vals vs ++ [.plain (.block bt body)] ++ rest⟩ dest) :
    ∃ (t : Store H) (g : Frame) (ws : List Val) (i j : Nat), i + j < N ∧
      StepsN P host i ⟨s, f, expression body⟩ ⟨t, g, vals ws⟩ ∧
      StepsN P host j ⟨t, g, vals vs ++ vals ws ++ rest⟩ dest :=
  Proofs.Wasm.Execution.Core.Inversion.Structured.block_seq_stepsN ht spec done run

/-- The isolated arm and the continuation together use fewer steps than the whole run. -/
theorem if_seq_stepsN (ht : f.module.blockType? bt = some ([], rs))
    (spec : AtRest P host ⟨s, f, expression (if k = 0 then no else yes)⟩
      (fun d => ∃ ws, d.code = vals ws))
    (done : ∀ c, ¬ Step P host dest c)
    (run : StepsN P host N ⟨s, f, vals vs ++ [constI32 k, .plain (.if_ bt yes no)] ++ rest⟩ dest) :
    ∃ (t : Store H) (g : Frame) (ws : List Val) (i j : Nat), i + j < N ∧
      StepsN P host i ⟨s, f, expression (if k = 0 then no else yes)⟩ ⟨t, g, vals ws⟩ ∧
      StepsN P host j ⟨t, g, vals vs ++ vals ws ++ rest⟩ dest :=
  Proofs.Wasm.Execution.Core.Inversion.Structured.if_seq_stepsN ht spec done run

/-- Reflect an inlined conditional. Only the chosen arm has to satisfy the
values-only contract. The suffix may trap, throw or branch. -/
theorem if_seq_inv (ht : f.module.blockType? bt = some ([], rs))
    (spec : AtRest P host ⟨s, f, expression (if k = 0 then no else yes)⟩
      (fun d => ∃ ws, d.code = vals ws))
    (done : ∀ c, ¬ Step P host dest c)
    (run : Steps P host ⟨s, f, vals vs ++ [constI32 k, .plain (.if_ bt yes no)] ++ rest⟩ dest) :
    ∃ (t : Store H) (g : Frame) (ws : List Val),
      Steps P host ⟨s, f, expression (if k = 0 then no else yes)⟩ ⟨t, g, vals ws⟩ ∧
      Steps P host ⟨t, g, vals vs ++ vals ws ++ rest⟩ dest :=
  Proofs.Wasm.Execution.Core.Inversion.Structured.if_seq_inv ht spec done run

theorem if_seq_iff (ht : f.module.blockType? bt = some ([], rs))
    (spec : AtRest P host ⟨s, f, expression (if k = 0 then no else yes)⟩
      (fun d => ∃ ws, d.code = vals ws))
    (done : ∀ c, ¬ Step P host dest c) :
    Steps P host ⟨s, f, vals vs ++ [constI32 k, .plain (.if_ bt yes no)] ++ rest⟩ dest ↔
      ∃ (t : Store H) (g : Frame) (ws : List Val),
        Steps P host ⟨s, f, expression (if k = 0 then no else yes)⟩ ⟨t, g, vals ws⟩ ∧
        Steps P host ⟨t, g, vals vs ++ vals ws ++ rest⟩ dest :=
  Proofs.Wasm.Execution.Core.Inversion.Structured.if_seq_iff ht spec done

end Silmaril.Wasm.Execution.Core.Inversion.Structured
