module

import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeLengthThms
import Silmaril.Wasm.Binaryen.Exe.Encode

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeLengthTests

open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Binaryen.Exe

example (t : Silmaril.Wasm.IntType) (e : OpTree) :
    ∃ bs, encInstrs (e.code t) = .ok bs :=
  encInstrs_tree t e

example (t : Silmaril.Wasm.IntType) (e : OpTree) :
    ∃ bs, encExpr (e.code t) = .ok bs ∧
      bs.length ≤ instrBound e + 1 :=
  encExpr_tree_bound t e

end Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeLengthTests
