module

import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWat.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWat.Thms
meta import Silmaril.Wasm.Wax.Full.CoreWat.Defs

/-! # Executable regression tests: structured `i32` bodies, printed and read back

These `#guard`s run in the interpreter. They are executable evidence, not proofs.
* Wax's native rendering of the model reads back as `treeMod .i32 (stCode e)` for an `if` inside
  a block, an `if` inside an `if` branch, an `if` as another `if`'s condition, and a deep mix.
* The printed body text for one nested sample, pinned.
* **Sample agreement with production lowering** (not a lowering theorem): production
  `Convert.decompile`, `Render.render` and `Pipeline.compileWat {} .plain` on
  `treeMod .i32 (stCode e)` print the same text as the model's rendering.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWatTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

def readsBack (e : STree) : Bool :=
  ((Wat.renderModule .plain (oneFuncLowered .i32 (stTcode e))).toOption.bind
    CoreWat.textCore).map reprStr == some (reprStr (treeMod .i32 (stCode e)))

def ifInBlock : STree := .blk (.ite (.local 0) (.local 1) (.local 0))
def ifInBranch : STree := .ite (.local 0) (.ite (.local 1) (.local 0) (.local 1)) (.local 1)
def ifInCond : STree := .ite (.ite (.local 0) (.local 1) (.local 0)) (.local 1)
  (.bin .add (.local 0) (.local 1))
def deep : STree := .bin .mul (.blk (.ite ifInCond (.blk ifInBranch) ifInBlock))
  (.bin .rotl (.local 0) (.local 1))

#guard readsBack ifInBlock
#guard readsBack ifInBranch
#guard readsBack ifInCond
#guard readsBack deep

#guard (Wat.renderInstrs (stTcode ifInBlock) 1).toOption == some
  ("  block (result i32)\n    local.get $x_0\n    if (result i32)\n      local.get $x_1\n" ++
   "    else\n      local.get $x_0\n    end\n  end\n")

def viaCompileWat (e : STree) : Option String := do
  let a ← (Convert.decompile (treeMod .i32 (stCode e))).toOption
  let s ← (Render.render a).toOption
  (Pipeline.compileWat {} .plain s.toUTF8).toOption

#guard (viaCompileWat ifInBranch).isSome
#guard viaCompileWat ifInBranch == (Wat.renderModule .plain (oneFuncLowered .i32
  (stTcode ifInBranch))).toOption
#guard viaCompileWat ifInBlock == (Wat.renderModule .plain (oneFuncLowered .i32
  (stTcode ifInBlock))).toOption

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWatTests
