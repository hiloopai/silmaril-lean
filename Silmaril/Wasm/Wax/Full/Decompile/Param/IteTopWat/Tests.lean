module

import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopWat.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopWat.Thms
meta import Silmaril.Wasm.Wax.Full.CoreWat.Defs

/-! # Executable regression tests: the explicit `if` model, printed and read back

These `#guard`s run in the interpreter. They are executable evidence, not proofs.
* For several condition and branch trees (a nested block, a rotation, `i64`), Wax's native
  rendering of the model's module reads back through `CoreWat.textCore` as
  `treeMod t (iteTopCode …)`.
* One sample agreement: for `if x_0 => i32 { do i32 { x_1 } } else { x_0 }`, production
  `compileWat .plain` prints the same text as the model `iteTopTcode .i32 (local 0)
  (blk (local 1)) (local 0)`. This is not a `compileWat` theorem.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopWatTests

meta section

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

def readsBack (t : IntType) (c a b : BTree) : Bool :=
  ((Wat.renderModule .plain (oneFuncLowered t (iteTopTcode t c a b))).toOption.bind
    CoreWat.textCore).map reprStr == some (reprStr (treeMod t (iteTopCode t c a b)))

#guard readsBack .i32 (.local 0) (.blk (.local 1)) (.local 0)
#guard readsBack .i64 (.bin .sub (.local 0) (.local 1)) (.bin .mul (.blk (.local 0)) (.local 1))
  (.blk (.blk (.local 1)))
#guard readsBack .i32 (.bin .rotl (.local 0) (.local 1)) (.local 1)
  (.bin .rotr (.local 1) (.local 0))

def iteSrc : String :=
  "type t_0 = fn(i32, i32) -> i32;\n#[export = \"run\"]\n" ++
  "fn f_0: t_0(x_0: i32, x_1: i32) -> i32 {\n" ++
  "    if x_0 => i32 { do i32 { x_1 } } else { x_0 };\n}\n"

#guard (Pipeline.compileWat {} .plain iteSrc.toUTF8).toOption.isSome

#guard (Pipeline.compileWat {} .plain iteSrc.toUTF8).toOption ==
  (Wat.renderModule .plain
    (oneFuncLowered .i32 (iteTopTcode .i32 (.local 0) (.blk (.local 1)) (.local 0)))).toOption

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopWatTests
