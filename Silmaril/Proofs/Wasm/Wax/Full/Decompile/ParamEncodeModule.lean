module

public import Silmaril.Wasm.Binaryen.Exe.Encode
public import Silmaril.Wasm.Wax.Full.Decompile.Param.EncodeComposeThms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamEncode
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Defs

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm
open Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- The singleton function's production code entry encodes for every literal.

This discharges the local-vector and expression body guards. The enclosing module
section bind remains a separate proof boundary. -/
theorem constI32_encCode_ok (b : BitVec 32) :
    ∃ bs, encCode (Silmaril.Wasm.Func.mk ⟨⟨0, by decide⟩⟩ [] [.intConst .i32 b]) = .ok bs := by
  have hb := constI32_body_bytes_bound b
  obtain ⟨body, hbody, hlen⟩ := hb
  have hl : encLocals ([] : List Silmaril.Wasm.ValType) = .ok [0] := by
    simp [encLocals, encVec, encList, encU32, encValType, groupLocals]
    rw [encU.eq_1]
    simp
    rfl
  have hguard : ([0] ++ body).length < 2 ^ 32 := by
    change body.length + 1 < 2 ^ 32
    omega
  refine ⟨encU ([0] ++ body).length ++ ([0] ++ body), ?_⟩
  simp only [encCode, hl, hbody]
  change (if ([] : List Silmaril.Wasm.ValType).length < 2 ^ 32 then _ else _) = _
  rw [ite_eq_left (by decide)]
  change (do
      let n ← encU32 ([0] ++ body).length
      pure (n ++ ([0] ++ body))) = _
  simp only [encU32]
  rw [ite_eq_left hguard]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
