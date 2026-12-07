module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64PositiveOperand.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.I64IntStage.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Literal.Thms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- The production dispatcher elaborates a nonnegative signed i64 magnitude at any
successor fuel and appends its numeric root to an arbitrary entry store. -/
theorem positive_i64_operand_at
    (cfg : Config) (fuel : Nat) (env : ModuleEnv) (st : State) (b : BitVec 64)
    (loc : Loc) (hpos : ¬ b.toInt < 0) :
    ∃ v, Literal.intType (toString b.toInt.toNat) = v ∧
      (v = .number ∨ v = .largeInt) ∧
      ((elabAt cfg (fuel + 1) (.mk (.int (toString b.toInt.toNat)) loc {})).run env).run st =
        .ok (.mk (.int (toString b.toInt.toNat)) ⟨#[st.store.nodes.size], loc⟩ {},
          { st with store := { st.store with nodes := st.store.nodes.push (.root v) } }) := by
  let v := Literal.intType (toString b.toInt.toNat)
  have hnonneg : 0 ≤ b.toInt := by omega
  have hbI : b.toInt ≤ 2 ^ 63 - 1 := BitVec.toInt_le
  have hcast : (b.toInt.toNat : Int) = b.toInt := Int.toNat_of_nonneg hnonneg
  have h64 : b.toInt.toNat < 2 ^ 64 := by
    have hi : b.toInt < (2 ^ 64 : Int) := by omega
    have hi' : (b.toInt.toNat : Int) < (2 ^ 64 : Int) := by
      rw [hcast]
      exact hi
    exact_mod_cast hi'
  have hv : v = .number ∨ v = .largeInt := by
    by_cases hsmall : b.toInt.toNat ≤ 0xFFFFFFFF
    · left
      dsimp [v]
      exact Silmaril.Wasm.Wax.Full.Decompile.Literal.intType_toString_of_le_i32 hsmall
    · right
      dsimp [v]
      unfold Literal.intType
      rw [Silmaril.Wasm.Wax.Full.Decompile.Literal.int64_repr h64]
      simp [Nat.not_le.mp hsmall]
  refine ⟨v, rfl, hv, ?_⟩
  unfold elabAt
  simpa [v] using
    (elab_int_numeric_stage cfg (elabAt cfg fuel) (elabCheckedAt cfg fuel)
      (toString b.toInt.toNat) loc {} env st v rfl hv)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
