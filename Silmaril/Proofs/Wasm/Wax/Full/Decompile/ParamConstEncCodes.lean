module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.EncodeComposeThms
public import Silmaril.Wasm.Binaryen.Exe.EncodeCodeGuardThms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ConstEncCodes

open Silmaril.Wasm
open Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem constI32_encCodes_eq (b : BitVec 32) :
    ∃ body, encExpr [.intConst .i32 b] = .ok body ∧
      encVec encCode (constI32 b).funcs =
        .ok (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)) := by
  obtain ⟨body, hbody, hlen⟩ := constI32_body_bytes_bound b
  have hloc : encLocals ([] : List ValType) = .ok [0] := by
    simp [encLocals, encVec, encList, encU32, encValType, groupLocals]
    rw [encU.eq_1]
    simp
    rfl
  have hentry : ([0] ++ body).length < 2 ^ 32 := by
    change body.length + 1 < 2 ^ 32
    omega
  have hb : (Func.mk ⟨⟨0, by decide⟩⟩ [] [.intConst .i32 b]).locals.length < 2 ^ 32 := by
    change 0 < 2 ^ 32
    decide
  have hcode : encCode (Func.mk ⟨⟨0, by decide⟩⟩ [] [.intConst .i32 b]) =
      .ok (encU ([0] ++ body).length ++ ([0] ++ body)) :=
    encCode_eq_of_parts (f := Func.mk ⟨⟨0, by decide⟩⟩ [] [.intConst .i32 b])
      (l := [0]) (e := body) hloc hbody hb hentry
  have hf : (constI32 b).funcs =
      [Func.mk ⟨⟨0, by decide⟩⟩ [] [.intConst .i32 b]] := by rfl
  refine ⟨body, hbody, ?_⟩
  rw [hf]
  simp only [encVec, encList, List.length_cons, List.length_nil, encU32,
    hcode, Except.bind, Except.pure, bind, pure]
  have hg : (0 : Nat) + 1 < 2 ^ 32 := by decide
  simp only [hg, ↓reduceIte, Nat.zero_add, List.append_nil, List.append_assoc]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ConstEncCodes
