module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.LoopBranch.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.BlockBody.Thms
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.LoopBranch.Readback

/-! # `loop`, branches and integer comparisons: read-back

* **context-independent read-back** (`loopInstr_bounded`): `loop` (#8613's bounded inverse with
  the production `loop` case), `br`/`br_if` at every relative depth, and every `intRelOp`, nested
  arbitrarily. No branch-scope hypothesis is needed or assumed.
* **module read-back**: `LoopFunctionsExports` is included in #8595's
  `ReadbackGlobalsFuncsExports`; #8613's `BlockFunctionsExports` is included in it.
* **branch scope, separate** (`InScope`, `BranchesInScope`): not a premise of any read-back
  theorem. It counts the function's implicit label, so a body starts at depth 1, and it fails
  outside the profile's forms (`not_inScope_brTable`, `not_inScope_return`).

`br_table` has no case in the canonical parser (`parseCanonical?` rejects it, and
`parseSupported?` falls back to `Source.module?`): no read-back theorem here covers it. Operand
stacks and branch result types are not checked: text read-back, not validation.
-/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding.Wat

/-- Every `LoopInstr` has a builder/parser inverse with separate fuels. -/
theorem loopInstr_bounded {i : Instr} (h : LoopInstr i) : BoundedPrefixInverse i :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.loopInstr_bounded h

theorem loopFunction_funcInverse {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export} {f : Func}
    (h : LoopFunctionIn ds f) :
    FuncInverse (moduleContextAll (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es))
      f :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.loopFunction_funcInverse h

theorem loopFunction_funcOK {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export} {f : Func}
    (h : LoopFunctionIn ds f) :
    FuncOK (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es) f :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.loopFunction_funcOK h

/-- Every global and function condition is discharged. -/
theorem loopFunctionsExports_member {m : Wasm.Module} (h : LoopFunctionsExports m) :
    ReadbackGlobalsFuncsExports m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.loopFunctionsExports_member h

/-- #8613's profile is included. -/
theorem loopFunctionsExports_of_block {m : Wasm.Module} (h : BlockFunctionsExports m) :
    LoopFunctionsExports m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.loopFunctionsExports_of_block h

/-- **Executable round trip with every stage named.** -/
theorem loopFunctionsExports_text_roundtrip {m : Wasm.Module} (h : LoopFunctionsExports m) :
    ∃ x text, moduleSyntax? m = some x ∧ renderWatDocument? x = some text ∧
      sexpWatFullExec? .core3 text = some x ∧ Wat.parseSupported? x = some m :=
  readbackGlobalsFuncsExports_text_roundtrip (loopFunctionsExports_member h)

/-- **Executable round trip.** -/
theorem loopFunctionsExports_canonicalReadback {m : Wasm.Module} (h : LoopFunctionsExports m) :
    canonicalReadback? m = some m :=
  readbackGlobalsFuncsExports_canonicalReadback (loopFunctionsExports_member h)

/-- `InScope` has no derivation for `br_table`. -/
theorem not_inScope_brTable {n : Nat} {ls : List LabelIdx} {l : LabelIdx} :
    ¬ InScope n (.brTable ls l) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.not_inScope_brTable

/-- `InScope` has no derivation for `return`. -/
theorem not_inScope_return {n : Nat} : ¬ InScope n .return_ :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.not_inScope_return

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
