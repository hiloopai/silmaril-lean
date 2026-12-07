module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NegativeI64Operand.Defs

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-! This closes the recursive production dispatcher for the negative i64 magnitude. The fixed
fuel unfolds once to the built-in `.int` arm. Unary negation, lane selection, and outer cast
dispatch remain outside this equation. -/
theorem negative_i64_operand_stage
    (cfg : Config) (env : ModuleEnv) (st : State) (b : BitVec 64) (li : Loc)
    (hneg : b.toInt < 0) :
    ∃ v, Literal.intType (toString (-b.toInt).toNat) = v ∧
      (v = .number ∨ v = .largeInt) ∧
      ((elabWith cfg (.mk (.int (toString (-b.toInt).toNat)) li {})).run env).run st =
        .ok (.mk (.int (toString (-b.toInt).toNat)) ⟨#[st.store.nodes.size], li⟩ {},
          { st with store := { st.store with nodes := st.store.nodes.push (Node.root v) } }) := by
  have hm := negative_magnitude_i64 b hneg
  rcases hm with hm | hm
  · refine ⟨.number, hm, Or.inl rfl, ?_⟩
    unfold elabWith
    rw [show dispatchFuel = 99999 + 1 from rfl]
    change ((elabDescWith cfg (elabAt cfg 99999) (elabCheckedAt cfg 99999)
      (.mk (.int (toString (-b.toInt).toNat)) li {})).run env).run st = _
    exact elab_int_numeric_stage cfg _ _ _ li {} env st .number hm (Or.inl rfl)
  · refine ⟨.largeInt, hm, Or.inr rfl, ?_⟩
    unfold elabWith
    rw [show dispatchFuel = 99999 + 1 from rfl]
    change ((elabDescWith cfg (elabAt cfg 99999) (elabCheckedAt cfg 99999)
      (.mk (.int (toString (-b.toInt).toNat)) li {})).run env).run st = _
    exact elab_int_numeric_stage cfg _ _ _ li {} env st .largeInt hm (Or.inr rfl)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
