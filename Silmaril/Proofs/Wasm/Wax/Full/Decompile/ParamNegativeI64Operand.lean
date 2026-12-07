module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NegativeI64Operand.Defs

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- The recursive `.int` operand of a negative i64 literal elaborates in production.
`negative_magnitude_i64` supplies only the numeric classification. Unary negation and
outer cast dispatch are outside this equation. -/
theorem negative_i64_operand_stage
    (cfg : Config) (rec : Instr Loc → ElabM TypedInstr)
    (chk : IValType → Instr Loc → ElabM TypedInstr)
    (env : ModuleEnv) (st : State) (b : BitVec 64) (li : Loc)
    (hneg : b.toInt < 0) :
    ∃ v, Literal.intType (toString (-b.toInt).toNat) = v ∧
      (v = .number ∨ v = .largeInt) ∧
      ((elabDescWith cfg rec chk (.mk (.int (toString (-b.toInt).toNat)) li {})).run env).run st =
        .ok (.mk (.int (toString (-b.toInt).toNat)) ⟨#[st.store.nodes.size], li⟩ {},
          { st with store := { st.store with nodes := st.store.nodes.push (Node.root v) } }) := by
  have hm := negative_magnitude_i64 b hneg
  rcases hm with hm | hm
  · refine ⟨.number, hm, Or.inl rfl, ?_⟩
    exact elab_int_numeric_stage cfg rec chk _ li {} env st .number hm (Or.inl rfl)
  · refine ⟨.largeInt, hm, Or.inr rfl, ?_⟩
    exact elab_int_numeric_stage cfg rec chk _ li {} env st .largeInt hm (Or.inr rfl)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
