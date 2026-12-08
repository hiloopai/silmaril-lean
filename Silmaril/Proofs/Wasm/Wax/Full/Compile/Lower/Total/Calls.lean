module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Calls.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Total.Basic

@[expose] public section

/-! # The calls lane recurses below every instruction -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Total

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lower Silmaril.Wasm.Wax.Full.Lower.Total
open Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Target

/-- The table index a call goes through is below the callee. -/
def calls_idxBelow (c : TypedInstr) : Elab.Calls.Callee Annot → Prop
  | .tableNamed _ idx _ | .tableCast _ idx _ _ | .tableInline _ idx _ _ => lowerDepth idx < lowerDepth c
  | _ => True

theorem calls_classify_idxBelow (t : Typing) (c : TypedInstr) :
    calls_idxBelow c (Calls.classifyTyped t c) := by
  rcases c with ⟨d, info, hints⟩
  unfold Calls.classifyTyped
  rw [show (Instr.mk d info hints).desc = d from rfl]
  extract_lets tableOf?
  clear_value tableOf?
  repeat' split
  all_goals simp only [calls_idxBelow]
  all_goals (try injections) <;> (try subst_vars) <;> depth_lt

theorem calls_lowerCall_restrict {i : TypedInstr} (r : TypedInstr → LowerM (List TInstr))
    (f : TypedInstr) (args : List TypedInstr) (hf : lowerDepth f < lowerDepth i)
    (ha : listDepth args < lowerDepth i) :
    Calls.lowerCall (restrict i r) f args = Calls.lowerCall r f args := by
  unfold Calls.lowerCall
  congr 1; funext t
  have hidx := calls_classify_idxBelow t f
  simp only
  cases hc : Calls.classifyTyped t f <;> rw [hc] at hidx <;> simp only [calls_idxBelow] at hidx
  all_goals first
    | simp only [restrict_of_lt r (Nat.lt_trans hidx hf), mapM_restrict r args ha]
    | simp only [restrict_of_lt r hf, mapM_restrict r args ha]
    | simp only [mapM_restrict r args ha]

theorem laneBelow_calls : LaneBelow Lower.Calls.lane := by
  intro i r
  rcases i with ⟨d, info, hints⟩
  simp only [Lower.Calls.lane, Lower.Calls.lower?]
  rw [show (Instr.mk d info hints).desc = d from rfl]
  cases d <;> simp (disch := depth_lt) only [Instr.info, lowerHooksOf_lowerInstr, restrict_of_lt,
    calls_lowerCall_restrict]

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Total
