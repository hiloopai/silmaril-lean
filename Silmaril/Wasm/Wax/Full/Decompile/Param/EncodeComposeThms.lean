module

public import Silmaril.Wasm.Binaryen.Exe.Encode
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamEncodeCompose

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Binaryen.Exe

theorem encU32_ok_of_lt {n : Nat} (h : n < 2 ^ 32) :
    ∃ bs, encU32 n = .ok bs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.encU32_ok_of_lt h

theorem encVec_singleton_ok {α : Type} {f : α → Except String (List UInt8)}
    {x : α} (h : ∃ bs, f x = .ok bs) :
    ∃ out, encVec f [x] = .ok out :=
  Proofs.Wasm.Wax.Full.Decompile.Param.encVec_singleton_ok h

theorem encSection_ok_of_count_pos {n : UInt8} {count : Nat} {body : List UInt8}
    (hc : count ≠ 0) (hbody : body.length < 2 ^ 32) :
    ∃ out, encSection n count body = .ok out :=
  Proofs.Wasm.Wax.Full.Decompile.Param.encSection_ok_of_count_pos hc hbody

theorem constI32_body_bytes_bound (b : BitVec 32) :
    ∃ body, encExpr [.intConst .i32 b] = .ok body ∧ body.length ≤ 7 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.constI32_body_bytes_bound b

end Silmaril.Wasm.Wax.Full.Decompile.Param
