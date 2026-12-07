module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64ElabStage.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamI64ElabStage

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

theorem typeConversion_i64_root (env : ModuleEnv) (s : State) (v : InferredType)
    (loc : Loc) (hstore : s.store = { nodes := #[.root (.valtype ⟨.i64, none⟩), .root v] })
    (hv : v = .number ∨ v = .largeInt) :
    ((typeConversion loc 1 (.ascribed .i64)).run env).run s =
      .ok (2, { s with store := { s.store with nodes :=
        #[.root (.valtype ⟨.i64, none⟩), .root (.valtype ⟨.i64, none⟩),
          .root (.valtype ⟨.i64, none⟩)] } }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.typeConversion_i64_root env s v loc hstore hv

theorem negative_magnitude_i64 (b : BitVec 64) (hneg : b.toInt < 0) :
    Literal.intType (toString (-b.toInt).toNat) = .number ∨
      Literal.intType (toString (-b.toInt).toNat) = .largeInt := by
  unfold Literal.intType
  rw [Literal.int64_repr (by have := BitVec.le_toInt (x := b); omega)]
  simp
  omega

theorem negative_i64_min_magnitude :
    (-((BitVec.ofInt 64 (-2 ^ 63)).toInt)).toNat = 2 ^ 63 := by
  decide

end Silmaril.Wasm.Wax.Full.Decompile.Param
