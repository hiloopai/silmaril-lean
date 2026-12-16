module

public import Silmaril.SSA.MLIR.SQLite.Defs
public import Silmaril.SSA.MLIRSSA.CF.Thms

public section

namespace Silmaril.MLIR.SQLite.Proofs

open Arith (Env)
open Silmaril.SSA.SQLite
open Silmaril.SSA.SimpleProfiles

theorem field_run (t : CallsABI.Ty) (off : Nat) (fallback : t.Val) (p : BitVec 64) (k : Nat) :
    run (fieldCfg t off fallback) (k + 3) (.cons p .nil) =
      (if p = 0#64 then .done fallback else readField t p off).bind
        (fun v => .done (some (.cons v .nil))) := by
  letI := treeMonad memory
  let input : Env [i64] := .cons p .nil
  let cfg := fieldCfg t off fallback
  let frame : CF.Frame (Label t) :=
    if (if p = 0#64 then 1#1 else 0#1).getLsbD 0 then ⟨.join, .cons fallback .nil⟩
    else ⟨.read, .nil⟩
  change CF.Ordered.runBlock cfg.block (CF.Ordered.Block.eval Body.eval)
    input (k + 2) (cfg.block frame.label) (frame.args.append input) = _
  by_cases h : p = 0#64
  · have hf : frame = ⟨.join, .cons fallback .nil⟩ := by simp [frame, h]
    rw [hf, ite_eq_left h]
    rfl
  · have hf : frame = ⟨.read, .nil⟩ := by simp [frame, h]
    rw [hf, ite_eq_right h]
    rfl

theorem specialize_run {d L Γ Δ} (cfg : CF.Ordered.Cfg (Body d) L Γ Δ) (x : Env Γ) (k : Nat) :
    run (specialize cfg x) k x = run cfg k x := by
  letI := treeMonad d
  rcases cfg with ⟨⟨body, term⟩, next⟩
  unfold specialize
  cases h : body.eval x with
  | ask op a rest => simp only [h]
  | done env =>
    cases term with
    | ret values => simp only [h]
    | br edge => simp only [h]
    | condBr test yes no =>
      simp only [h]
      apply Silmaril.MLIRSSA.CF.run_eq
      · simp only [CF.Ordered.Block.eval, h]
        change Tree.done (.inl ((if (env.get test).getLsbD 0 then yes else no).eval env)) =
          Tree.done (d := d) (Sum.inl (β := Env Δ)
            (if (env.get test).getLsbD 0 then yes.eval env else no.eval env))
        split <;> rfl
      · intro fr
        rfl

end Silmaril.MLIR.SQLite.Proofs
