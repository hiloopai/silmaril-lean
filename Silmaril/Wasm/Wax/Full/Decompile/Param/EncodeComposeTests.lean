module

import Silmaril.Wasm.Wax.Full.Decompile.Param.EncodeComposeThms

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.EncodeComposeTests

open Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full.Decompile.Param

example : ∃ bs, encU32 7 = .ok bs := encU32_ok_of_lt (by decide)

example {α : Type} {f : α → Except String (List UInt8)} {x : α}
    (h : ∃ bs, f x = .ok bs) : ∃ out, encVec f [x] = .ok out :=
  encVec_singleton_ok h

example : ∃ out, encSection 1 1 [0x60] = .ok out :=
  encSection_ok_of_count_pos (by decide) (by decide)

example (b : BitVec 32) :
    ∃ body, encExpr [.intConst .i32 b] = .ok body ∧ body.length ≤ 7 :=
  constI32_body_bytes_bound b

end Silmaril.Wasm.Wax.Full.Decompile.Param.EncodeComposeTests
