module

import Silmaril.Wasm.Execution.Core.Inversion.Structured.Thms
import Silmaril.Wasm.Execution.Core.Inversion.Thms

/-! # Conditional exits, including dead code and a failing arm -/

namespace Silmaril.Proofs.Wasm.Execution.Core.Inversion.Structured.Examples

open Silmaril.Wasm Silmaril.Wasm.Execution.Core Silmaril.Wasm.Execution.Core.Inversion.Structured
  Silmaril.Wasm.Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H} {f : Frame}

private abbrev bt : BlockType := .value (.num (.int .i32))
private def yes : Expr := [.intConst .i32 6, .br ⟨0⟩, .unreachable]
private def no : Expr := [.unreachable]
private def test (k : BitVec 32) : Expr := [.intConst .i32 k, .if_ bt yes no]

private theorem const_guard (k : BitVec 32) : Guard P host s f [.intConst .i32 k] := by
  intro d h _
  rcases h.cases_head with rfl | ⟨_, st, _⟩
  · exact ⟨k, rfl⟩
  · exact (Step.not_vals (vs := [.i32 k]) st).elim

example {k : BitVec 32} (hk : k ≠ 0) :
    Steps P host ⟨s, f, expression (test k)⟩ ⟨s, f, vals [.i32 6]⟩ := by
  apply (guard_iff (bt := bt) (yes := yes) (no := no) rfl (const_guard k)
    (LabelExit.vals (n := 1) (cont := []) [.i32 6])).mpr
  refine ⟨s, f, k, expression yes, .refl, ?_, ?_⟩
  · rw [ite_eq_right hk]
  · exact .brZero (vs' := []) (vs := [.i32 6]) (rest := [.plain .unreachable]) rfl rfl

example : Steps P host ⟨s, f, expression (test 0)⟩ ⟨s, f, [.trap]⟩ := by
  apply (guard_iff (bt := bt) (yes := yes) (no := no) rfl (const_guard 0)
    (LabelExit.trap (n := 1) (cont := []))).mpr
  exact ⟨s, f, 0, [.trap], .refl, .single (.parametric .unreachable), .trap⟩

/-- The inactive arm may be arbitrary. Preserve the lower stack and all
continuation effects, with both directions for every terminal endpoint. -/
example (vs : List Val) (rest : List Admin) (inactive : Expr) (d : Config H)
    (stop : ∀ c, ¬ Step P host d c) :
    Steps P host ⟨s, f, vals vs ++ [constI32 0, .plain (.if_ bt inactive [.intConst .i32 8])] ++ rest⟩ d ↔
      Steps P host ⟨s, f, vals vs ++ [constI32 8] ++ rest⟩ d := by
  have spec : AtRest P host ⟨s, f, expression [.intConst .i32 8]⟩
      (fun c => ∃ ws, c.code = vals ws) := by
    intro c h hs
    obtain ⟨k, eq⟩ := const_guard 8 c h hs
    exact ⟨_, eq⟩
  rw [if_seq_iff (bt := bt) (k := 0) (yes := inactive) (no := [.intConst .i32 8]) rfl spec stop]
  constructor
  · rintro ⟨t, g, ws, h, more⟩
    rcases h.cases_head with e | ⟨_, st, _⟩
    · obtain ⟨rfl, rfl, eqCode⟩ := Config.mk.inj e
      rw [← eqCode] at more
      exact more
    · exact (Step.not_vals (vs := [.i32 8]) st).elim
  · intro h
    exact ⟨s, f, [.i32 8], .refl, h⟩

end Silmaril.Proofs.Wasm.Execution.Core.Inversion.Structured.Examples
