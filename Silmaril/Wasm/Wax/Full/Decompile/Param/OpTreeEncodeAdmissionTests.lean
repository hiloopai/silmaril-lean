module

import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeAdmissionThms

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeAdmissionTests

open Silmaril.Wasm.Wax.Full.Decompile.Param

example (t : Silmaril.Wasm.IntType) (e : OpTree) :
    ((true && !(treeMod t (e.code t)).data.isEmpty) ||
      (Silmaril.Wasm.Binary.Core.codesDataIdxs
        ((treeMod t (e.code t)).funcs.map fun f => (f.locals, f.body))).isEmpty) = true :=
  treeMod_encode_admitted t e

end Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeAdmissionTests
