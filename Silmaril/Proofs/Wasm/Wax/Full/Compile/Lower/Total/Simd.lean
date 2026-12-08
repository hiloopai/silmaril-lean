module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Simd.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Total.Basic

@[expose] public section

/-! # The SIMD lane recurses below every instruction -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Total

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lower Silmaril.Wasm.Wax.Full.Lower.Total
open Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Target

theorem simd_mapM_restrict_drop {i : TypedInstr} (r : TypedInstr → LowerM (List TInstr))
    (l : List TypedInstr) (k : Nat) (h : listDepth l < lowerDepth i) :
    (l.drop k).mapM (restrict i r) = (l.drop k).mapM r :=
  mapM_restrict r _ (Nat.lt_of_le_of_lt (listDepth_drop l k) h)

theorem laneBelow_simd : LaneBelow Lower.Simd.lane := by
  intro i r
  rcases i with ⟨d, info, hints⟩
  simp only [Lower.Simd.lane, Lower.Simd.lower?]
  rw [show (Instr.mk d info hints).desc = d from rfl]
  cases d
  case call f args =>
    rcases f with ⟨fd, fi, fh⟩
    cases fd <;> simp (disch := depth_lt) only [Lower.Simd.lowerAll, Instr.desc,
      lowerHooksOf_lowerInstr, restrict_of_lt, mapM_restrict,
      simd_mapM_restrict_drop]
  all_goals with_reducible rfl

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Total
