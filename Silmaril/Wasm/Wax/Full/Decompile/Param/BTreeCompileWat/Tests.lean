module

import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeCompileWat.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeCompileWat.Thms

/-! # Executable regression tests: production `compileWat` on the block subprofile

These `#guard`s run the production chain in the interpreter: `Convert.decompile`,
`Render.render`, `Pipeline.compileWat {} .plain` and `CoreWat.textCore`. They are executable
evidence, not proofs.
* For rotation-free trees with blocks, the chain returns `bMod t e`.
* `compileWat`'s text equals Wax's rendering of `btLowered t e`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeCompileWatTests

meta section

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

def compiled (t : IntType) (e : BTree) : Option String := do
  let a ← (Convert.decompile (bMod t e)).toOption
  let s ← (Render.render a).toOption
  (Pipeline.compileWat {} .plain s.toUTF8).toOption

def chain (t : IntType) (e : BTree) : Bool :=
  ((compiled t e).bind CoreWat.textCore).map reprStr == some (reprStr (bMod t e))

def bLeft : BTree := .bin .add (.local 0) (.blk (.bin .mul (.local 1) (.local 0)))
def bNest : BTree := .blk (.bin .sub (.blk (.local 1)) (.blk (.blk (.local 0))))

#guard chain .i32 bLeft
#guard chain .i64 bLeft
#guard chain .i32 bNest
#guard chain .i64 (.blk (.bin .xor (.local 0) (.local 1)))

#guard (compiled .i32 bLeft).isSome
#guard compiled .i32 bLeft == (Wat.renderModule .plain (btLowered .i32 bLeft)).toOption
#guard compiled .i64 bNest == (Wat.renderModule .plain (btLowered .i64 bNest)).toOption

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeCompileWatTests
