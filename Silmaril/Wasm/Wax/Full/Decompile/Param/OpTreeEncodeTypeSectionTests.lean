module

import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeTypeSectionThms

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeTypeSectionTests

open Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full.Decompile.Param

example (t : Silmaril.Wasm.IntType) (e : OpTree) :
    ∃ body, encVec encRecType (treeMod t (e.code t)).types = .ok body ∧
      encSection 1 1 body = .ok ([1] ++ encU body.length ++ body) :=
  encTypeSection_tree_eq t e

end Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeTypeSectionTests
