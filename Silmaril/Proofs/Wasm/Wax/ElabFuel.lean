module

public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Defs

public section

namespace Silmaril.Wasm.Wax.Elab.Proofs

open Full.Fragment

private theorem bodyFuel_append (as bs : List Instr) :
    bodyFuel (as ++ bs) + 1 = bodyFuel as + bodyFuel bs := by
  induction as with
  | nil => simp [bodyFuel, Nat.add_comm]
  | cons a as ih => simp only [List.cons_append, bodyFuel]; omega

theorem instrFuel_lowerWhile (l : Option String) (c : Instr) (s : Option Instr) (b : List Instr) :
    instrFuel (lowerWhile l c s b) + 2 ≤ instrFuel (.while_ l c s b) := by
  have h := bodyFuel_append b (s.toList ++ [.br (l.getD whileLoopLabel) none])
  cases l <;> cases s <;>
    simp [lowerWhile, instrFuel, optFuel, bodyFuel, elseFuel, List.append_assoc] at h ⊢ <;> omega

theorem instrFuel_compoundExpansion (x : String) (op : Binop) (v : Instr) :
    instrFuel (compoundExpansion x op v) + 2 = instrFuel (.set x (some op) v) := by
  simp only [compoundExpansion, instrFuel]; omega

private theorem instrFuel_pos (e : Instr) : 0 < instrFuel e := by
  cases e
  case set x op v => cases op <;> simp only [instrFuel] <;> omega
  all_goals simp only [instrFuel]; omega

theorem scalarDepth_lt_instrFuel (e : Instr) : scalarDepth e < instrFuel e := by
  fun_induction scalarDepth e
  · simp only [instrFuel]; omega
  · simp only [instrFuel]; omega
  · apply instrFuel_pos

theorem bodyFuel_adequate (es : List Instr) :
    es.length < bodyFuel es ∧ ∀ e ∈ es, scalarDepth e + es.length + 1 < bodyFuel es := by
  induction es with
  | nil => simp [bodyFuel]
  | cons a es ih =>
    simp only [List.length_cons, bodyFuel, List.mem_cons]
    obtain ⟨hl, hd⟩ := ih
    refine ⟨by omega, ?_⟩
    intro e he
    rcases he with rfl | he
    · have := scalarDepth_lt_instrFuel e
      omega
    · have := hd e he
      omega

end Silmaril.Wasm.Wax.Elab.Proofs
