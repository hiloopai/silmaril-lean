module

import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesMixedModule.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesEncode.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesMixedModule.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesEncode.Defs

/-! # Executable regression tests: mixed-body KTree documents

These `#guard`s run in the interpreter. They are executable evidence on samples, not proofs; the
general statement is `KTreesMixedModule.parseSupported_ktreesMixedDoc`. Production
`parseSupported?` reads the generated mixed document as `ktreesMod fs` (compared by `repr`) for
the all-flat plans, the all-folded plans, and root-flat plans with folded operands. That holds on
the mixed-width sample and on a non-ASCII, escaped export name. A folded out-of-range call
under a flat operator is rejected. No string is parsed here. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesMixedModuleTests

meta section

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Wax.Full.Decompile.Param

def rootFlat {t : IntType} : (c : KTree t) → KMix c
  | .bin o a b => .bin o (.fold a) (.fold b)
  | .call j a b => .call j (.fold a) (.fold b)
  | c => .fold c

def readsBack (P : (f : KFn) → KMix f.2) (fs : List (String × KFn)) : Bool :=
  match parseSupported? (ktreesMixedDoc P fs) with
  | some m => reprStr m == reprStr (ktreesMod fs)
  | none => false

def unicodeFs : List (String × KFn) :=
  [("hé\"\\\n😀", ⟨.i64, .call 1 (.param 1) (.lit 5)⟩),
   ("g", ⟨.i64, .bin .sub (.param 0) (.call 0 (.lit 1) (.bin .rotr (.param 1) (.lit 2)))⟩)]

#guard readsBack (fun f => KMix.flat f.2) ktreesSample
#guard readsBack (fun f => KMix.fold f.2) ktreesSample
#guard readsBack (fun f => rootFlat f.2) ktreesSample
#guard readsBack (fun f => rootFlat f.2) unicodeFs

-- A folded call to `$f_1` under a flat `i32.add`, with only `$f_0` in scope: rejected.
#guard (parseSupported? (ktreesMixedDoc (fun f => rootFlat f.2)
  [("f", ⟨.i32, .bin .add (.call 1 (.param 0) (.param 1)) (.param 1)⟩)])).isNone

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesMixedModuleTests
