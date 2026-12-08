module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Methods.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Total.Basic

@[expose] public section

/-! # The numeric-methods lane recurses below every instruction -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Total

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lower Silmaril.Wasm.Wax.Full.Lower.Total
open Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Target

theorem laneBelow_methods : LaneBelow Methods.lane := by
  intro i r
  rcases i with ⟨d, info, hints⟩
  simp only [Methods.lane, Methods.lowerLane]
  rw [show (Instr.mk d info hints).desc = d from rfl]
  cases d
  case call f args =>
    rcases f with ⟨fd, fi, fh⟩
    cases fd
    case structGet recv meth =>
      simp (disch := depth_lt) only [lowerHooksOf_lowerInstr, restrict_of_lt, mapM_restrict]
    all_goals with_reducible rfl
  all_goals with_reducible rfl

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Total
