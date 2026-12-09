module

import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeFuncSectionThms

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeFuncSectionTests

open Silmaril.Wasm
open Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full.Decompile.Param

example (t : IntType) (e : OpTree) :
    encVec (fun f : Func => pure (encIdx f.type)) (treeMod t (e.code t)).funcs =
        .ok (encU 1 ++ encU 0) ∧
      encSection 3 1 (encU 1 ++ encU 0) =
        .ok ([3] ++ encU (encU 1 ++ encU 0).length ++ (encU 1 ++ encU 0)) :=
  encFuncSection_tree_eq t e

end Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeFuncSectionTests
