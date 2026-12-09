module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64PositiveOperand.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamI64PositiveOperand

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

theorem positive_i64_operand_at
    (cfg : Config) (fuel : Nat) (env : ModuleEnv) (st : State) (b : BitVec 64)
    (loc : Loc) (hpos : ¬ b.toInt < 0) :
    ∃ v, Literal.intType (toString b.toInt.toNat) = v ∧
      (v = .number ∨ v = .largeInt) ∧
      ((elabAt cfg (fuel + 1) (.mk (.int (toString b.toInt.toNat)) loc {})).run env).run st =
        .ok (.mk (.int (toString b.toInt.toNat)) ⟨#[st.store.nodes.size], loc⟩ {},
          { st with store := { st.store with nodes := st.store.nodes.push (.root v) } }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.positive_i64_operand_at cfg fuel env st b loc hpos

end Silmaril.Wasm.Wax.Full.Decompile.Param
