module

public import Silmaril.Wasm.Binaryen.Exe.Encode
import Silmaril.Proofs.Wasm.Binaryen.Exe.EncodeLocals

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Exe

open Silmaril.Wasm

/-- Production local encoding succeeds for any numeric local list below the Wasm `u32` limit.
The result is bounded by the vector-count prefix and six bytes per run. -/
theorem encLocals_nums_ok_length (ts : List NumType) (hlen : ts.length < 2 ^ 32) :
    ∃ bs, encLocals (ts.map ValType.num) = .ok bs ∧ bs.length ≤ 5 + 6 * ts.length :=
  Proofs.Wasm.Binaryen.Exe.encLocals_nums_ok_length ts hlen

end Silmaril.Wasm.Binaryen.Exe
