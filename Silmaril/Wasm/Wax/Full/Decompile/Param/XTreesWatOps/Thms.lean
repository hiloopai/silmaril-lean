module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreesWatOps.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamXTreesWatOps

/-! # `XTrees` modules through canonical Binaryen WAT: every node kind except `select`

This extends the `CallInstr` slice (`XTreesWat`) with five instruction families, in new
XTrees-specific files. The shared printer, parser and read-back interfaces are unchanged.

* **Prefix inverses** (proved in `ParamXTreesWatOps`). Each added instruction is a production
  `Nullary` leaf. The canonical builder prints it as one keyword, and the production sequence
  parser `parseInstructionsFuel?` reads that keyword back as exactly the instruction, whatever
  follows:
  * `floatRelOp` and `floatUnOp`, at every float type and operator;
  * `intTestOp _ .eqz`;
  * `convert`, at every conversion;
  * `intUnOp t op`, whenever production names it (`intUnName t op` defined).
* **The profile.** `XWatInstr` is the integer and float leaves of the `CallInstr` slice, plus
  the five families, closed under numeric `block` and `if`.
  `xwatFunctionsExports_canonicalReadback` composes it through the same production composition
  `CallGlobal` uses (`bbody_parse`, `bodyFunction_inverse`, `readbackGlobalsFuncsExports`).
* **`XTrees`** (`xtreesModL_xwat_canonicalReadback`). Production `canonicalReadback?` returns
  `xtreesModL fs` exactly, with its full `Bodies.bfnMod` shell, whenever every write and value
  tree is in `XTree.InWat`. That is every node kind except `select`, with printer-named integer
  unary operators.

**Premises:**
* `fs.length ≤ 2 ^ 32`;
* the subset;
* `xlocalsBoundedL fs`;
* `NameOK` export names, which are printable ASCII other than `"` and `\`.

There is no typing premise and no validation claim.

**`select` is not covered by this proof.** The canonical builder prints `.select none` as
`select`, but the production canonical sequence parser has no `select` case, so the canonical
fast path of `parseSupported?` rejects such a module. The executable test shows that the
certified `Source.module?` fallback of `parseSupported?` still returns the module exactly.
Proving that is a different route, the source parser on canonical syntax, and it is not claimed
here.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

/-- The profile composes to an exact canonical round trip. -/
theorem xwatFunctionsExports_canonicalReadback {m : Silmaril.Wasm.Module}
    (h : XWatFunctionsExports m) : canonicalReadback? m = some m :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreesWatOps.xwatFunctionsExports_canonicalReadback h

/-- `XTrees` modules in `XTree.InWat` are in the profile. -/
theorem xtreesModL_xwatMember (fs : List (String × XFnL)) (hlen : fs.length ≤ 2 ^ 32)
    (hsub : ∀ p ∈ fs, p.2.InWat = true) (hnames : ∀ p ∈ fs, NameOK p.1)
    (hb : xlocalsBoundedL fs) : XWatFunctionsExports (xtreesModL fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreesWatOps.xtreesModL_xwatMember fs hlen hsub hnames hb

/-- **Canonical Binaryen WAT read-back** of every `XTrees` node kind except `select`. -/
theorem xtreesModL_xwat_canonicalReadback (fs : List (String × XFnL))
    (hlen : fs.length ≤ 2 ^ 32) (hsub : ∀ p ∈ fs, p.2.InWat = true)
    (hnames : ∀ p ∈ fs, NameOK p.1) (hb : xlocalsBoundedL fs) :
    canonicalReadback? (xtreesModL fs) = some (xtreesModL fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreesWatOps.xtreesModL_xwat_canonicalReadback fs hlen
    hsub hnames hb

end Silmaril.Wasm.Wax.Full.Decompile.Param
