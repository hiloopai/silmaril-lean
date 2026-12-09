module

import Silmaril.Wasm.Binaryen.Exe.EncodeLocalsThms

namespace Silmaril.Wasm.Binaryen.Exe.EncodeLocalsTests

open Silmaril.Wasm

example : ∃ bs, encLocals (([] : List NumType).map ValType.num) = .ok bs ∧
    bs.length ≤ 5 + 6 * ([] : List NumType).length := by
  simpa using encLocals_nums_ok_length [] (by decide)

example : encLocals (([] : List NumType).map ValType.num) = .ok [0] := by
  have h0 : encU 0 = [0] := by decide +kernel
  simp [encLocals, encVec, encList, encU32, encValType, groupLocals, h0]
  rfl

example : ∃ bs, encLocals ([.int .i32, .int .i32, .int .i64, .float .f32].map ValType.num) = .ok bs ∧
    bs.length ≤ 5 + 6 * ([.int .i32, .int .i32, .int .i64, .float .f32] : List NumType).length :=
  encLocals_nums_ok_length _ (by decide)

example : ∃ bs, encLocals ([.int .i32, .int .i64, .int .i32, .int .i64].map ValType.num) = .ok bs ∧
    bs.length ≤ 5 + 6 * ([.int .i32, .int .i64, .int .i32, .int .i64] : List NumType).length :=
  encLocals_nums_ok_length _ (by decide)

end Silmaril.Wasm.Binaryen.Exe.EncodeLocalsTests
