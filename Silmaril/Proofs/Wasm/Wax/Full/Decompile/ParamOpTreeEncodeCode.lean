module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeLengthThms
public import Silmaril.Wasm.Binaryen.Exe.EncodeCodeGuardThms
public import Silmaril.Wasm.Binaryen.Exe.EncodeBase

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeEncode

open Silmaril.Wasm
open Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem encLocals_nil : encLocals ([] : List Silmaril.Wasm.ValType) = .ok [0] := by
  simp [encLocals, encVec, encList, encU32, encValType, groupLocals]
  rw [encU.eq_1]
  simp
  rfl

theorem encCode_tree_eq (t : IntType) (e : OpTree)
    (hsize : instrBound e + 2 < 2 ^ 32) :
    ∃ body, encExpr (e.code t) = .ok body ∧
      encCode (Silmaril.Wasm.Func.mk ⟨⟨0, by decide⟩⟩ [] (e.code t)) =
        .ok (encU ([0] ++ body).length ++ ([0] ++ body)) := by
  obtain ⟨body, hbody, hlen⟩ := encExpr_tree_bound t e
  have hcode : ([0] ++ body).length < 2 ^ 32 := by
    change body.length + 1 < 2 ^ 32
    have hbody' : body.length ≤ instrBound e + 1 := hlen
    omega
  have hentry := encCode_eq_of_parts (f := Silmaril.Wasm.Func.mk ⟨⟨0, by decide⟩⟩ [] (e.code t))
    (l := [0]) (e := body) encLocals_nil hbody
    (by change ([] : List Silmaril.Wasm.ValType).length < 2 ^ 32; decide) hcode
  exact ⟨body, hbody, hentry⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeEncode
