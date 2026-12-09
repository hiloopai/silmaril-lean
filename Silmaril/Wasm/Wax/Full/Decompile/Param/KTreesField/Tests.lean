module

import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesField.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesEncode.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxContext.Defs
import Silmaril.Wasm.Binaryen.Toolkit.WatSource
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesField.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesEncode.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxContext.Defs
meta import Silmaril.Wasm.Binaryen.Toolkit.WatSource

/-! # Executable regression tests: the function-field read

These `#guard`s run in the interpreter. They are executable evidence on samples, not proofs; the
general statement is `KTreesField.field_kFnTree`. The context has the type names `$t_0`, `$t_1`
with their function types, and the function names `$f_0 … $f_(n-1)`. Production `Source.field?`
reads every sample field as its declarations: the function of type `tyNum f.1` with no locals
and code `f.2.code` (compared by `repr`), then its export. It names the function. The
export may be any string: one with non-ASCII characters, a quote, a backslash and a control
character decodes back exactly. The type check rejects a field whose type index names the
other width's type, and a call outside the function names is rejected. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesFieldTests

meta section

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Text.Core
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

def ctx (n : Nat) : IdCtx :=
  { types := [some "t_0", some "t_1"], fields := [[], []],
    typedefs := [some (funcRec (treeFT .i32), 0), some (funcRec (treeFT .i64), 0)],
    funcs := kFuncNames n }

def readsAs (n i : Nat) (f : KFn) (name : String) : Bool :=
  match Source.field? (ctx n) (kFnTree i f name) with
  | some r =>
    (match r.1.1 with
      | [.func fn, .exportSelf nm] => fn.type.toNat == tyNum f.1 && fn.locals.isEmpty &&
          reprStr fn.body == reprStr f.2.code && nm == name
      | _ => false) &&
      r.1.2.1.funcs == [some (Convert.funcName i)] && r.1.2.2.isEmpty
  | none => false

#guard ktreesSample.zipIdx.all fun (p, i) => readsAs ktreesSample.length i p.2 p.1

-- Any export string: non-ASCII, a quote, a backslash and a control character.
#guard readsAs 3 0 ⟨.i32, .call 1 (.param 0) (.lit 7)⟩ "hé\"\\\n😀"

-- The type check: if `$t_0` names the `i64` type, the `i32` parameters do not match it.
def swapped : IdCtx :=
  { ctx 1 with typedefs := [some (funcRec (treeFT .i64), 0), some (funcRec (treeFT .i32), 0)] }

#guard readsAs 1 0 ⟨.i32, .param 0⟩ "f"
#guard (Source.field? swapped (kFnTree 0 ⟨.i32, .param 0⟩ "f")).isNone

-- A call outside the function names is rejected.
#guard !readsAs 1 0 ⟨.i32, .call 1 (.param 0) (.param 1)⟩ "f"

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesFieldTests
