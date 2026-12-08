module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Control.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Total.Basic

@[expose] public section

/-! # The control lane recurses below every instruction -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Total

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lower Silmaril.Wasm.Wax.Full.Lower.Total
open Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Target

theorem laneBelow_control : LaneBelow Control.lane := by
  intro i r
  rcases i with ⟨d, info, hints⟩
  simp only [Control.lane]
  rw [show (Instr.mk d info hints).desc = d from rfl]
  cases d
  case while_ l c s b =>
    cases s <;> cases l <;> simp (disch := depth_lt) only [Control.lowerOwned, Instr.desc,
      lowerHooksOf_lowerInstr, lowerHooksOf_lowerSeq, restrict_of_lt, mapM_restrict]
  case if_ l t c th el =>
    cases el <;> simp (disch := depth_lt) only [Control.lowerOwned, Instr.desc,
      lowerHooksOf_lowerInstr, lowerHooksOf_lowerSeq, restrict_of_lt, mapM_restrict]
  all_goals simp (disch := depth_lt) only [Control.lowerOwned, Instr.desc,
    lowerHooksOf_lowerInstr, lowerHooksOf_lowerSeq, restrict_of_lt, mapM_restrict]

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Total
