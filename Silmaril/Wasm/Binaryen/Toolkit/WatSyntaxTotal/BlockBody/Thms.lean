module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.BlockBody.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.LocalBody.Thms
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.BlockBody.Readback

/-! # Structured `block` and `if` bodies: read-back

* **separate fuels** (`BoundedPrefixInverse`): builder fuel `≥ instructionDepth`, parser fuel
  `≥ d` with `0 < tokenNodes xs` and `d ≤ tokenNodes xs`. Every #8609 leaf has `d = 0`.
* **body induction** (`bbody_parse`): a body of such instructions parses back from fuel
  `> Σ tokenNodes`, which `parseInstructions?`'s production budget exceeds.
* **structured instances** (`blockInstr_bounded`): `block` with `d = Σ + 2` and `if` with
  `d = max Σₗ Σᵣ + 2`, both within the folded token's own node count, nested arbitrarily, with an
  empty or numeric result type.
* **module read-back**: `BlockFunctionsExports` is included in #8595's
  `ReadbackGlobalsFuncsExports`, and #8609's `LocalFunctionsExports` is included in it.

Labels and branch targets, operand stacks and result types are not checked: text read-back, not
scope or stack validation.
-/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding.Wat

/-- Every `BlockInstr` has a builder/parser inverse with separate fuels. -/
theorem blockInstr_bounded {i : Instr} (h : BlockInstr i) : BoundedPrefixInverse i :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.blockInstr_bounded h

/-- **Body read-back** for bounded instructions. -/
theorem bbody_parse {is : List Instr} (h : ∀ i ∈ is, BoundedPrefixInverse i) :
    ∃ parts, (∀ J, is.mapM (instructionTreeAt? J) = some parts) ∧
      Wat.parseInstructions? parts.flatten = some is :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.bbody_parse h

theorem blockFunction_funcInverse {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export} {f : Func}
    (h : BlockFunctionIn ds f) :
    FuncInverse (moduleContextAll (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es))
      f :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.blockFunction_funcInverse h

theorem blockFunction_funcOK {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export} {f : Func}
    (h : BlockFunctionIn ds f) :
    FuncOK (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es) f :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.blockFunction_funcOK h

/-- Every global and function condition is discharged. -/
theorem blockFunctionsExports_member {m : Wasm.Module} (h : BlockFunctionsExports m) :
    ReadbackGlobalsFuncsExports m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.blockFunctionsExports_member h

/-- #8609's profile is included. -/
theorem blockFunctionsExports_of_local {m : Wasm.Module} (h : LocalFunctionsExports m) :
    BlockFunctionsExports m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.blockFunctionsExports_of_local h

/-- **Executable round trip with every stage named.** -/
theorem blockFunctionsExports_text_roundtrip {m : Wasm.Module} (h : BlockFunctionsExports m) :
    ∃ x text, moduleSyntax? m = some x ∧ renderWatDocument? x = some text ∧
      sexpWatFullExec? .core3 text = some x ∧ Wat.parseSupported? x = some m :=
  readbackGlobalsFuncsExports_text_roundtrip (blockFunctionsExports_member h)

/-- **Executable round trip.** -/
theorem blockFunctionsExports_canonicalReadback {m : Wasm.Module} (h : BlockFunctionsExports m) :
    canonicalReadback? m = some m :=
  readbackGlobalsFuncsExports_canonicalReadback (blockFunctionsExports_member h)

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
