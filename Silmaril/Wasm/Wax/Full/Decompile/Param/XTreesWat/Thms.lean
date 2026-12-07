module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreesWat.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.CallGlobal.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamXTreesWat

/-! # `XTrees` modules through canonical Binaryen WAT: the `CallInstr` slice

The production canonical read-back chain is `canonicalReadback?`:
* the canonical builder `moduleSyntax?`;
* the renderer `renderWatDocument?`;
* the full lexer and bracketer `sexpWatFullExec? .core3`;
* `parseSupported?`.

This first slice proves that `xtreesModL fs` round-trips exactly through it, when every write
tree and value tree uses only the `XTree.InCall` node kinds:
* local reads, integer and float constants, `local.tee`;
* integer and float binary operators, integer comparisons;
* numeric `block` and `if`;
* direct calls.

The module keeps the full `Bodies.bfnMod` shell: one declared type per function, numeric declared
locals, `local.set` writes before the value, and every function exported in order.

**How.** `xtreesModL fs` is a member of the production read-back profile
`Wat.Total.CallFunctionsExports` (`xtreesModL_callMember`). Its read-back theorem
`callFunctionsExports_canonicalReadback` then applies. No printer, lexer or parser interface is
changed.

**Premises, all explicit:**
* `fs.length ≤ 2 ^ 32`, so the type index `i` names declared type `i`;
* every function in the subset (`XFnL.InCall`);
* `xlocalsBoundedL fs`: parameters plus declared locals below `2 ^ 32`;
* every export name is `NameOK`. This is the read-back profile's own name condition: its UTF-8
  bytes are printable ASCII other than `"` and `\`, which the canonical printer writes
  literally. Names that need escapes are **not** covered by this slice.

No typing premise is needed (`xtypesOkL`, the decompiler's). Read-back is a condition on syntax,
not Wasm validation: local, function and label indices and operand types are not checked here.
Float comparisons, `eqz`, float unary operators, `select`, integer unary operators and
conversions are outside this slice.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

/-- The `CallInstr` slice of `XTrees` is in the canonical read-back profile. -/
theorem xtreesModL_callMember (fs : List (String × XFnL)) (hlen : fs.length ≤ 2 ^ 32)
    (hsub : ∀ p ∈ fs, p.2.InCall = true) (hnames : ∀ p ∈ fs, NameOK p.1)
    (hb : xlocalsBoundedL fs) : CallFunctionsExports (xtreesModL fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreesWat.xtreesModL_callMember fs hlen hsub hnames hb

/-- **Canonical Binaryen WAT read-back** of the `CallInstr` slice of `XTrees`. -/
theorem xtreesModL_canonicalReadback (fs : List (String × XFnL)) (hlen : fs.length ≤ 2 ^ 32)
    (hsub : ∀ p ∈ fs, p.2.InCall = true) (hnames : ∀ p ∈ fs, NameOK p.1)
    (hb : xlocalsBoundedL fs) :
    canonicalReadback? (xtreesModL fs) = some (xtreesModL fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreesWat.xtreesModL_canonicalReadback fs hlen hsub
    hnames hb

end Silmaril.Wasm.Wax.Full.Decompile.Param
