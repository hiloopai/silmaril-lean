module

import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeThms

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeTests

open Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full.Decompile.Param

example (t : Silmaril.Wasm.IntType) (e : OpTree) :
    ∃ bs, encInstrs (e.code t) = .ok bs :=
  encInstrs_tree t e

end Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeTests
