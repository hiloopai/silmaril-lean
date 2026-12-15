module

public import Silmaril.Wasm.Execution.Core.Inversion.Structured.Defs
public import Silmaril.Wasm.Abstract.HostCall.Defs
import Silmaril.Wasm.Abstract.HostCall.Thms
import Silmaril.Wasm.Execution.Core.Inversion.Exits.Thms
import Silmaril.Wasm.Execution.Core.Sim.Context
import Silmaril.Wasm.SingleThreaded.Determinism.Vals
import Silmaril.Proofs.Wasm.Execution.Core.Inversion.Structured.Block

public section
namespace Silmaril.Proofs.Wasm.Execution.Core.Inversion.Structured

open Silmaril.Wasm Silmaril.Wasm.Execution.Core Silmaril.Wasm.Execution.Core.Inversion.Structured
  Silmaril.Wasm.Numerics Silmaril.Wasm.Validation Silmaril.Wasm.Abstract Silmaril.Wasm.SingleThreaded

variable {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H} {f : Frame}
  {bt : BlockType} {rs : List CValType} {cond yes no : Expr}
  {N : Nat} {dest : Config H} {m : Nat} {cont : Expr} {out : List Admin}

theorem values_stepsN {pre rest : List Admin}
    (spec : AtRest P host ⟨s, f, pre⟩ (fun d => ∃ vs, d.code = vals vs))
    (done : ∀ c, ¬ Step P host dest c)
    (run : StepsN P host N ⟨s, f, pre ++ rest⟩ dest) :
    ∃ (t : Store H) (g : Frame) (vs : List Val) (i j : Nat), i + j ≤ N ∧
      StepsN P host i ⟨s, f, pre⟩ ⟨t, g, vals vs⟩ ∧
      StepsN P host j ⟨t, g, vals vs ++ rest⟩ dest := by
  obtain ⟨⟨t, g, code⟩, i, first, hi, stop, cuts⟩ := stepsN_seq_split run done
  obtain ⟨vs, eq⟩ := spec _ (stepsN_steps first) stop
  change code = _ at eq
  subst code
  rcases cuts with ⟨ws, e, more⟩ | ⟨e, _⟩ | ⟨a, e, _⟩ | rfl
  · change vals vs = vals ws at e
    rw [← e] at more
    exact ⟨t, g, vs, i, N - i, by omega, first, more⟩
  · exact (Det.vals_ne_append_cons (k := []) rfl e).elim
  · exact (Det.vals_ne_append_cons (k := [.ref (.exn a)]) rfl e).elim
  · exact ⟨t, g, vs, i, 0, hi, first, .refl _⟩

private theorem cond_split (guard : Guard P host s f cond)
    (done : ∀ c, ¬ Step P host dest c)
    (run : StepsN P host N ⟨s, f, expression (cond ++ [.if_ bt yes no])⟩ dest) :
    ∃ (t : Store H) (g : Frame) (k : BitVec 32) (i j : Nat), i + j ≤ N ∧
      StepsN P host i ⟨s, f, expression cond⟩ ⟨t, g, vals [.i32 k]⟩ ∧
      StepsN P host j ⟨t, g, vals [.i32 k] ++ [.plain (.if_ bt yes no)]⟩ dest := by
  have spec : AtRest P host ⟨s, f, expression cond⟩ (fun d => ∃ vs, d.code = vals vs) := by
    intro d h hs
    obtain ⟨k, eq⟩ := guard d h hs
    exact ⟨_, eq⟩
  rw [expression, List.map_append] at run
  obtain ⟨t, g, vs, i, j, le, pre, next⟩ := values_stepsN spec done run
  obtain ⟨k, eq⟩ := guard _ (stepsN_steps pre) (fun _ => Step.not_vals)
  change vals vs = vals [.i32 k] at eq
  rw [eq] at pre next
  exact ⟨t, g, k, i, j, le, pre, next⟩

theorem guard_stepsN (ht : f.module.blockType? bt = some ([], rs))
    (guard : Guard P host s f cond) (exit : LabelExit m cont dest.code out)
    (run : StepsN P host N ⟨s, f, expression (cond ++ [.if_ bt yes no])⟩ dest) :
    ∃ (t : Store H) (g : Frame) (k : BitVec 32) (b : List Admin) (i j : Nat), i + j < N ∧
      StepsN P host i ⟨s, f, expression cond⟩ ⟨t, g, vals [.i32 k]⟩ ∧
      StepsN P host j ⟨t, g, expression (if k = 0 then no else yes)⟩
        ⟨dest.store, dest.frame, b⟩ ∧ LabelExit rs.length [] b dest.code := by
  obtain ⟨t, g, k, i, j, le, pre, next⟩ := cond_split guard (labelExit_stuck exit) run
  have hg : g.module = f.module := (stepsN_steps pre).frame_module
  rw [← hg] at ht
  obtain ⟨b, j', lt, arm, lab⟩ := if_stepsN (args := []) ht rfl exit next
  exact ⟨t, g, k, b, i, j', by omega, pre, arm, lab⟩

theorem guard_iff (ht : f.module.blockType? bt = some ([], rs))
    (guard : Guard P host s f cond) (exit : LabelExit m cont dest.code out) :
    Steps P host ⟨s, f, expression (cond ++ [.if_ bt yes no])⟩ dest ↔
      ∃ (t : Store H) (g : Frame) (k : BitVec 32) (b : List Admin),
        Steps P host ⟨s, f, expression cond⟩ ⟨t, g, vals [.i32 k]⟩ ∧
        Steps P host ⟨t, g, expression (if k = 0 then no else yes)⟩
          ⟨dest.store, dest.frame, b⟩ ∧ LabelExit rs.length [] b dest.code := by
  constructor
  · intro run
    obtain ⟨_, count⟩ := stepsN_of_steps run
    obtain ⟨t, g, k, b, _, _, _, pre, arm, lab⟩ := guard_stepsN ht guard exit count
    exact ⟨t, g, k, b, stepsN_steps pre, stepsN_steps arm, lab⟩
  · rintro ⟨t, g, k, b, pre, arm, lab⟩
    have hg : g.module = f.module := pre.frame_module
    rw [← hg] at ht
    rw [expression, List.map_append]
    exact (Sim.Steps.append_right pre _).trans
      ((if_iff (args := []) ht rfl exit).mpr ⟨b, arm, lab⟩)

theorem guard_atRest (ht : f.module.blockType? bt = some ([], rs))
    (guard : Guard P host s f cond) {Q : Config H → Prop}
    (arms : ∀ t g k, Steps P host ⟨s, f, expression cond⟩ ⟨t, g, vals [.i32 k]⟩ →
      AtRest P host ⟨t, g, expression (if k = 0 then no else yes)⟩
        (fun d => (∃ r : Result, d.code = r.toAdmin) ∧ Q d)) :
    AtRest P host ⟨s, f, expression (cond ++ [.if_ bt yes no])⟩
      (fun d => (∃ r : Result, d.code = r.toAdmin) ∧ Q d) := by
  intro c run done
  obtain ⟨_, count⟩ := stepsN_of_steps run
  obtain ⟨t, g, k, _, _, _, pre, next⟩ := cond_split guard done count
  have hg : g.module = f.module := (stepsN_steps pre).frame_module
  rw [← hg] at ht
  exact if_atRest (args := []) ht rfl (arms t g k (stepsN_steps pre)) c (stepsN_steps next) done

theorem guard_result_iff (ht : f.module.blockType? bt = some ([], rs))
    (guard : Guard P host s f cond)
    (arms : ∀ t g k, Steps P host ⟨s, f, expression cond⟩ ⟨t, g, vals [.i32 k]⟩ →
      ResultExits P host rs.length ⟨t, g, expression (if k = 0 then no else yes)⟩)
    {u : Store H} {F : Frame} {r : Result} :
    Steps P host ⟨s, f, expression (cond ++ [.if_ bt yes no])⟩ ⟨u, F, r.toAdmin⟩ ↔
      ∃ (t : Store H) (g : Frame) (k : BitVec 32),
        Steps P host ⟨s, f, expression cond⟩ ⟨t, g, vals [.i32 k]⟩ ∧
        Steps P host ⟨t, g, expression (if k = 0 then no else yes)⟩ ⟨u, F, r.toAdmin⟩ := by
  rw [guard_iff ht guard (LabelExit.result (n := 0) (cont := []) r)]
  constructor
  · rintro ⟨t, g, k, b, pre, arm, lab⟩
    obtain ⟨q, eq⟩ := arms t g k pre arm lab
    change b = _ at eq
    subst b
    have e : r.toAdmin = q.toAdmin := lab.of_result
    exact ⟨t, g, k, pre, e.symm ▸ arm⟩
  · rintro ⟨t, g, k, pre, arm⟩
    exact ⟨t, g, k, _, pre, arm, LabelExit.result r⟩

end Silmaril.Proofs.Wasm.Execution.Core.Inversion.Structured
