module

import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeBytesWat.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeBytesWat.Thms

/-! # Executable regression tests: rotation-free `BTree` from bytes, through WAT, to Core

These `#guard`s run the production chain in the interpreter. They are executable evidence, not
proofs, and they do not establish the encoder premise in general. The chain is:
* `encodeModule?`, then `Convert.decompileBytes`;
* `Render.render`;
* `Pipeline.compileWat {} .plain`;
* `CoreWat.textCore`.

For rotation-free trees with blocks, the chain returns `bMod t e`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeBytesWatTests

meta section

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

def bytesChain (t : IntType) (e : BTree) : Bool :=
  (do
    let bs ← (Silmaril.Wasm.Binaryen.Exe.encodeModule? (bMod t e)).toOption
    let a ← (Convert.decompileBytes ⟨bs.toArray⟩).toOption
    let s ← (Render.render a).toOption
    let w ← (Pipeline.compileWat {} .plain s.toUTF8).toOption
    CoreWat.textCore w).map reprStr == some (reprStr (bMod t e))

#guard bytesChain .i32 (.bin .add (.local 0) (.blk (.bin .mul (.local 1) (.local 0))))
#guard bytesChain .i64 (.blk (.bin .sub (.blk (.local 1)) (.blk (.blk (.local 0)))))
#guard bytesChain .i32 (.blk (.local 0))

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeBytesWatTests
