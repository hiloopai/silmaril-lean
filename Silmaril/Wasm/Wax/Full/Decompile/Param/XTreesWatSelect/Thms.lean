module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreesWatSelect.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.SelectBody.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamXTreesWatSelect

/-! # `XTrees` modules through canonical Binaryen WAT: every node kind, including `select`

This widens `XTreesWatNumeric` to the Binaryen read-back profile
`Wat.Total.SelectFunctionsExports` (`SelectBody`), which adds untyped `select` to
`NumericBody`. The Wax side imports only that profile's public `Thms` header.

**The theorem** (`xtreesModL_select_canonicalReadback`). Production `canonicalReadback?` returns
`xtreesModL fs` exactly, with its full `Bodies.bfnMod` shell (one declared type per function,
numeric declared locals, `local.set` writes, exports), whenever every write and value tree is in
`XTree.InSelect`. That is every `XTrees` node kind: local reads, constants, `local.tee`, integer
and float binary operators and comparisons, `eqz`, float unary operators, conversions,
printer-named integer unary operators, numeric `block` and `if`, direct calls, and `select`.
`XTrees`' `select` compiles to the untyped `.select none`; there is no typed `select` node.

**Premises:**
* `fs.length ≤ 2 ^ 32`;
* the subset (`XFnL.InSelect`);
* `xlocalsBoundedL fs`;
* `NameOK` export names (printable ASCII other than `"` and `\`, the shared profile's
  condition).

No typing premise is needed, and there is no validation claim.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

/-- `XTrees` modules in `XTree.InSelect` are in the `SelectBody` profile. -/
theorem xtreesModL_selectMember (fs : List (String × XFnL)) (hlen : fs.length ≤ 2 ^ 32)
    (hsub : ∀ p ∈ fs, p.2.InSelect = true) (hnames : ∀ p ∈ fs, NameOK p.1)
    (hb : xlocalsBoundedL fs) : SelectFunctionsExports (xtreesModL fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreesWatSelect.xtreesModL_selectMember fs hlen hsub
    hnames hb

/-- **Canonical Binaryen WAT read-back** of every `XTrees` node kind, including `select`. -/
theorem xtreesModL_select_canonicalReadback (fs : List (String × XFnL))
    (hlen : fs.length ≤ 2 ^ 32) (hsub : ∀ p ∈ fs, p.2.InSelect = true)
    (hnames : ∀ p ∈ fs, NameOK p.1) (hb : xlocalsBoundedL fs) :
    canonicalReadback? (xtreesModL fs) = some (xtreesModL fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreesWatSelect.xtreesModL_select_canonicalReadback fs
    hlen hsub hnames hb

end Silmaril.Wasm.Wax.Full.Decompile.Param
