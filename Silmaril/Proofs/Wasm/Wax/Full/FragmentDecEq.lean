module

public import Silmaril.Wasm.Wax.Full.Fragment.DecEq.Defs

/-! # Proofs: `DecEq.beq` decides equality of fragment instructions

One induction over `Wax.Instr.rec` (six motives). Each case splits the second argument:
different constructors are refuted by `cases`, and equal ones are closed with the induction
hypotheses as rewrite rules.
-/

public section

namespace Silmaril.Wasm.Wax.Full.Fragment.DecEq.Proofs

open Silmaril.Wasm.Wax Silmaril.Wasm.Wax.Full.Fragment.DecEq

theorem beq_iff (a : Instr) : ∀ b, beq a b = true ↔ a = b := by
  apply Instr.rec
    (motive_1 := fun a => ∀ b, beq a b = true ↔ a = b)
    (motive_2 := fun as => ∀ bs, beqs as bs = true ↔ as = bs)
    (motive_3 := fun a => ∀ b, beqOpt a b = true ↔ a = b)
    (motive_4 := fun a => ∀ b, beqOptList a b = true ↔ a = b)
    (motive_5 := fun a => ∀ b, beqInits a b = true ↔ a = b)
    (motive_6 := fun p => ∀ b, beqOpt p.2 b = true ↔ p.2 = b)
  all_goals intros
  all_goals rename_i b
  all_goals cases b
  all_goals first
    | (constructor <;> intro h <;> cases h)
    | (simp [beq, beqs, beqOpt, beqOptList, beqInits, and_assoc, Prod.ext_iff, *]; done)
    | (rename_i h1 t1 ih1 ih2 h2 t2
       obtain ⟨x, v⟩ := h1
       obtain ⟨y, w⟩ := h2
       simp_all [beqInits])
end Silmaril.Wasm.Wax.Full.Fragment.DecEq.Proofs
