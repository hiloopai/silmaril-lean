module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreesWatNumeric.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.NumericBody.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamXTreesWatNumeric

/-! # `XTrees` modules through canonical Binaryen WAT: every node kind except `select`

This widens the `CallInstr` slice (`XTreesWat`, #9357) to the Binaryen read-back profile
`Wat.Total.NumericFunctionsExports` (`NumericBody`). The Wax side imports only that profile's
public `Thms` header.

**The theorem** (`xtreesModL_numeric_canonicalReadback`). Production `canonicalReadback?`
returns `xtreesModL fs` exactly, with its full `Bodies.bfnMod` shell (one declared type per
function, numeric declared locals, `local.set` writes, exports), whenever every write and value
tree is in `XTree.InNumeric`. That is every node kind except `select`: local reads, constants,
`local.tee`, integer and float binary operators and comparisons, `eqz`, float unary operators,
conversions, printer-named integer unary operators, numeric `block` and `if`, and direct calls.

**Premises:**
* `fs.length ≤ 2 ^ 32`;
* the subset (`XFnL.InNumeric`);
* `xlocalsBoundedL fs`;
* `NameOK` export names (printable ASCII other than `"` and `\`, the shared profile's
  condition).

No typing premise is needed, and there is no validation claim.

**`select`** is not covered by a proof: the canonical sequence parser has no `select` case, so
the canonical fast path rejects it. Any behaviour of the `Source.module?` fallback on it is
outside this theorem.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

/-- `XTrees` modules in `XTree.InNumeric` are in the `NumericBody` profile. -/
theorem xtreesModL_numericMember (fs : List (String × XFnL)) (hlen : fs.length ≤ 2 ^ 32)
    (hsub : ∀ p ∈ fs, p.2.InNumeric = true) (hnames : ∀ p ∈ fs, NameOK p.1)
    (hb : xlocalsBoundedL fs) : NumericFunctionsExports (xtreesModL fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreesWatNumeric.xtreesModL_numericMember fs hlen hsub
    hnames hb

/-- **Canonical Binaryen WAT read-back** of every `XTrees` node kind except `select`. -/
theorem xtreesModL_numeric_canonicalReadback (fs : List (String × XFnL))
    (hlen : fs.length ≤ 2 ^ 32) (hsub : ∀ p ∈ fs, p.2.InNumeric = true)
    (hnames : ∀ p ∈ fs, NameOK p.1) (hb : xlocalsBoundedL fs) :
    canonicalReadback? (xtreesModL fs) = some (xtreesModL fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreesWatNumeric.xtreesModL_numeric_canonicalReadback fs
    hlen hsub hnames hb

end Silmaril.Wasm.Wax.Full.Decompile.Param
