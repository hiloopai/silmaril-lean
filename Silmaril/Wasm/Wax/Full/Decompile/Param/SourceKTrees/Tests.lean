module

import Silmaril.Wasm.Wax.Full.Decompile.Param.SourceKTrees.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.SourceKTrees.Thms

/-! # Source text of the `KTree` profile through the production pipeline

* A kernel-checked instance of `toOutput_parseBytes_ktreesText` on two mutually recursive `i32`
  functions with literals, an operator and calls; all premises are discharged by `decide`.
* Executable evidence (`#guard`, interpreter only): production `parseBytes` then
  `Pipeline.toOutput {}` succeeds on that text, and fails on the same functions exported under
  one duplicated name, which the theorem's `Nodup` premise excludes. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.SourceKTreesTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.SourceKTrees

/-- `f_0(x_0, x_1) = f_1(x_0, 7)` and `f_1(x_0, x_1) = x_0 + f_0(x_1, x_0)`, both `i32`. -/
abbrev good : List (String × KFn) :=
  [("a", ⟨.i32, .call 1 (.param 0) (.lit 7)⟩),
   ("b", ⟨.i32, .bin .add (.param 0) (.call 0 (.param 1) (.param 0))⟩)]

abbrev dup : List (String × KFn) := good.map fun p => ("run", p.2)

example : ∃ p o, parseBytes (ktreesText good).toUTF8 = .ok p ∧ Pipeline.toOutput {} p = .ok o ∧
    Resolve.module_ {} (ktreesLowered good) = .ok o :=
  toOutput_parseBytes_ktreesText good (by decide) (by decide) (by decide)

/-- Whether production parse then `toOutput {}` succeeds on the rendered text. -/
def runs (fs : List (String × KFn)) : Bool :=
  match parseBytes (ktreesText fs).toUTF8 with
  | .ok p => (Pipeline.toOutput {} p).isOk
  | .error _ => false

#guard runs good
#guard !runs dup

end Silmaril.Wasm.Wax.Full.Decompile.Param.SourceKTreesTests
