module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.IndirectCall.Thms
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatRender
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.IndirectCall.Defs

/-! # Explicit-index indirect and tail calls: executable text pin

The renderer is not evaluated in the kernel, so the canonical texts of the syntax-only and the
in-scope witness are pinned executably. These `#guard`s pin **rendering only**: they do not lex or
parse the string, and they are not theorems. The read-back theorems in `IndirectCall/Thms` are
S-expression read-back, plus the general existential text step `renderModule_exec_total`. -/

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.IndirectCall.Example

open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.IndirectCall

#guard Silmaril.Wasm.Binaryen.Toolkit.renderWatDocument? indirectTree ==
  some ("(module (type (func (param i32) (result i32))) " ++
    "(func (type 0) (local) i32.const 7 local.get 0 call_indirect 0 (type 0)) " ++
    "(func (type 0) (local) i32.const 7 local.get 0 return_call_indirect 0 (type 0)))")
#guard Silmaril.Wasm.Binaryen.Toolkit.renderWatDocument? tableTree ==
  some ("(module (type (func (param i32) (result i32))) (table 1 (ref null func)) " ++
    "(func (type 0) (local) i32.const 7 local.get 0 call_indirect 0 (type 0)) " ++
    "(func (type 0) (local) i32.const 7 local.get 0 return_call_indirect 0 (type 0)))")

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.IndirectCall.Example
