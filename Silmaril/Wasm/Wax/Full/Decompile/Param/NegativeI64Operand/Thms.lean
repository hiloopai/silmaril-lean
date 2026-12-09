module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NegativeI64Operand.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamNegativeI64Operand

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

theorem negative_i64_operand_at
    (cfg : Config) (fuel : Nat) (env : ModuleEnv) (st : State) (b : BitVec 64) (li : Loc)
    (hneg : b.toInt < 0) :
    ∃ v, Literal.intType (toString (-b.toInt).toNat) = v ∧
      (v = .number ∨ v = .largeInt) ∧
      ((elabAt cfg (fuel + 1) (.mk (.int (toString (-b.toInt).toNat)) li {})).run env).run st =
        .ok (.mk (.int (toString (-b.toInt).toNat)) ⟨#[st.store.nodes.size], li⟩ {},
          { st with store := { st.store with nodes := st.store.nodes.push (Node.root v) } }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.negative_i64_operand_at cfg fuel env st b li hneg

theorem negative_i64_operand_stage
    (cfg : Config) (env : ModuleEnv) (st : State) (b : BitVec 64) (li : Loc)
    (hneg : b.toInt < 0) :
    ∃ v, Literal.intType (toString (-b.toInt).toNat) = v ∧
      (v = .number ∨ v = .largeInt) ∧
      ((elabWith cfg (.mk (.int (toString (-b.toInt).toNat)) li {})).run env).run st =
        .ok (.mk (.int (toString (-b.toInt).toNat)) ⟨#[st.store.nodes.size], li⟩ {},
          { st with store := { st.store with nodes := st.store.nodes.push (Node.root v) } }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.negative_i64_operand_stage cfg env st b li hneg

end Silmaril.Wasm.Wax.Full.Decompile.Param
