module

import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeExportSectionThms

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeExportSectionTests

open Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full.Decompile.Param

example (t : Silmaril.Wasm.IntType) (e : OpTree) :
    encVec encExport (treeMod t (e.code t)).exports =
        .ok (encU 1 ++ [3, 114, 117, 110, 0, 0]) ∧
      encSection 7 1 (encU 1 ++ [3, 114, 117, 110, 0, 0]) =
        .ok ([7] ++ encU (encU 1 ++ [3, 114, 117, 110, 0, 0]).length ++
          (encU 1 ++ [3, 114, 117, 110, 0, 0])) :=
  encExportSection_tree_eq t e

end Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeExportSectionTests
