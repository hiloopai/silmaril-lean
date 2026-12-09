module

import Silmaril.Wasm.Wax.Full.Decompile.Param.IteCompileWat.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.IteCompileWat.Thms

/-! # Executable regression tests: condition-freeness of the shared `if` model

These `#guard`s run in the interpreter. They are executable evidence, not proofs.
* The decompiled AST has no conditions on samples, including rotations.
* Production `parseString` on the rendered source gives a module with no open conditions.
* The production chain `Convert.decompile`, `Render.render`, `Pipeline.compileWat {} .plain`,
  `CoreWat.textCore` returns `iMod` on samples, rotations included.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.IteCompileWatTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Conditions

def cRot : BTree := .bin .rotl (.local 0) (.local 1)

#guard (occModule (iAst (.local 0) (.blk (.local 1)) (.local 0))).isEmpty
#guard (occModule (iAst cRot (.local 1) (.bin .rotr (.local 1) (.local 0)))).isEmpty

#guard ((Render.render (iAst cRot (.blk (.local 0)) (.local 1))).toOption.bind fun s =>
  (parseString s).toOption).map (fun p => (Pipeline.openConds p).isEmpty) == some true

def chain (c a b : BTree) : Bool :=
  ((do
    let ast ← (Convert.decompile (iMod c a b)).toOption
    let s ← (Render.render ast).toOption
    let w ← (Pipeline.compileWat {} .plain s.toUTF8).toOption
    CoreWat.textCore w)).map reprStr == some (reprStr (iMod c a b))

#guard chain (.local 0) (.blk (.local 1)) (.local 0)
#guard chain (.bin .add (.blk (.local 0)) (.local 1)) (.bin .mul (.local 1) (.local 0))
  (.blk (.blk (.local 1)))
#guard chain (.bin .rotl (.local 0) (.local 1)) (.local 1) (.bin .rotr (.local 1) (.local 0))

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.IteCompileWatTests
