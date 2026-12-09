module

import Silmaril.Wasm.Wax.Full.Decompile.Param.EncodeThms

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.EncodeTests

example (b : BitVec 32) :
    (Silmaril.Wasm.Binaryen.Exe.encS b.toInt).length ≤ 5 :=
  encS_i32_length_le b

end Silmaril.Wasm.Wax.Full.Decompile.Param.EncodeTests
