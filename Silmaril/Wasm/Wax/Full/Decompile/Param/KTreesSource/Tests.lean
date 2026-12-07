module

import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesSource.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesEncode.Defs
import Silmaril.Wasm.Binaryen.Toolkit.WatSource
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesSource.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesEncode.Defs
meta import Silmaril.Wasm.Binaryen.Toolkit.WatSource

/-! # Executable regression tests: the body expression read with named calls

These `#guard`s run in the interpreter. They are executable evidence on samples, not proofs; the
general statement is `KTreesSource.kexpr_srcToks`. In a context whose locals are `$x_0`, `$x_1`
and whose functions are `$f_0 … $f_(n-1)`, production `Source.expr?` reads every sample body's
tokens as its code (compared by `repr`, as `Instr` has no decidable equality). A call to a name
outside the function context is rejected. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesSourceTests

meta section

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Text.Core
open Silmaril.Wasm.Wax.Full.Decompile.Param

def ctx (n : Nat) : IdCtx := { locals := [some "x_0", some "x_1"], funcs := kFuncNames n }

def readsAs (n : Nat) (f : KFn) : Bool :=
  match Source.expr? (ctx n) f.2.srcToks with
  | some e => reprStr e.1 == reprStr f.2.code
  | none => false

#guard ktreesSample.all fun p => readsAs ktreesSample.length p.2

-- A call to `$f_2` is rejected when only `$f_0` and `$f_1` are in scope.
#guard !readsAs 2 ⟨.i64, .call 2 (.param 0) (.param 1)⟩

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesSourceTests
