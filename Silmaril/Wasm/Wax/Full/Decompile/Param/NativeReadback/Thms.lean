module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncLex.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxModule.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeWaxField.Thms

/-! # Production `.plain` WAT read-back of both tree families, from the native renderer

**The renderer** is Wax's native printer `Wat.renderModule .plain`, the production function
that `Pipeline.compileWat … .plain` prints with. The statements take two forms:
* **Output-indexed** (`textCore_of_renderModule_*`, `sourceModule_of_renderModule_*`). The only
  hypothesis is the renderer-return equation
  `h : Wat.renderModule .plain (treeLowered t e) = .ok txt` (or the same for `ctreeLowered t c`),
  and the conclusion is about that `txt`.
* **Paired success and read-back** (`plainReadback_*`). This form has no hypothesis. The renderer
  returns `.ok` of the exact text `oneFuncText t (flatBodyText body)`, and that text reads back.

Neither form has a hypothesis on the body or the tree. Every operator tree `e`, every constant
tree `c` and both integer types `t` are covered.

**The read-back** is the production reader `CoreWat.textCore`: `sexpWatFullExec? .core3`, then
`parseSupported?`. It returns exactly the original Core module, `treeMod t (e.code t)` or
`treeMod t c.code`. Through `Source.module?` the result is the same.

**How it composes.** No extra hypotheses are introduced along the way.
1. `OneFuncLex`: the rendered text is read as the family tree, `waxTree t e` or
   `ctreeWaxTree t c`. This goes through the generic path: the pre-layout identity, the module
   layout `oneFuncText`, the flat-line lexing, the header prefix property and bracketing at
   production fuel.
2. The existing unconditional family parser facts: `module_waxTree` and `parseSupported_waxTree`
   (`OpTreeWaxModule`), and `module_ctreeWaxTree` and `parseSupported_ctreeWaxTree`
   (`CTreeWaxField`).

The body-generic parser interface (`module_oneFuncWaxTree`) is not used. A body-generic
corollary is separate work.

**Comparison with the existing read-back facts.** `renderModule_treeLowered_readback` and
`renderModule_ctreeLowered_readback` already give an `∃ txt` read-back. They route through the
**auxiliary** texts `waxText t e` and `ctreeWaxText t c`. Those are specification strings built
from the layout functions and equated to the renderer's output per family
(`renderModule_treeLowered_eq`). They are not the renderer. The theorems here:
* are indexed by the native renderer's own return value (`textCore_of_renderModule_*`), and do
  not mention `waxText` or `ctreeWaxText`;
* name that text exactly as `oneFuncText t (flatBodyText body)` (`plainReadback_*`), the common
  header around the flat body. `OneFuncText.waxText_eq_oneFuncText` relates it to the auxiliary
  texts.

**Scope.** These are single-function modules of the two tree families, with the concrete
common header and flat bodies. The result is text read-back to the Core module. It is not Wasm
validation. It says nothing about lowering or elaboration (`Task.lowerTree` and similar stay
where they are) or about other module shapes.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Formats.SExpEncoding.Wat

/-! ## Operator trees -/

/-- Every output of the native renderer on `treeLowered t e` reads back as the Core module. -/
theorem textCore_of_renderModule_treeLowered (t : IntType) (e : OpTree) {txt : String}
    (h : Wat.renderModule .plain (treeLowered t e) = .ok txt) :
    CoreWat.textCore txt = some (treeMod t (e.code t)) := by
  rw [CoreWat.textCore, sexpWatFullExec_renderModule_treeLowered t e h, Option.bind_some,
    parseSupported_waxTree]

/-- The same through `Source.module?`. -/
theorem sourceModule_of_renderModule_treeLowered (t : IntType) (e : OpTree) {txt : String}
    (h : Wat.renderModule .plain (treeLowered t e) = .ok txt) :
    ((sexpWatFullExec? .core3 txt).bind fun x => (Source.module? x).map Subtype.val) =
      some (treeMod t (e.code t)) := by
  rw [sexpWatFullExec_renderModule_treeLowered t e h, Option.bind_some, module_waxTree]

/-- The native renderer succeeds with the exact text, and that text reads back. -/
theorem plainReadback_treeLowered (t : IntType) (e : OpTree) :
    Wat.renderModule .plain (treeLowered t e) = .ok (oneFuncText t (flatBodyText (e.tcode t))) ∧
      CoreWat.textCore (oneFuncText t (flatBodyText (e.tcode t))) = some (treeMod t (e.code t)) :=
  ⟨renderModule_treeLowered_flat t e,
    textCore_of_renderModule_treeLowered t e (renderModule_treeLowered_flat t e)⟩

/-! ## Constant trees -/

/-- Every output of the native renderer on `ctreeLowered t c` reads back as the Core module. -/
theorem textCore_of_renderModule_ctreeLowered (t : IntType) (c : CTree t) {txt : String}
    (h : Wat.renderModule .plain (ctreeLowered t c) = .ok txt) :
    CoreWat.textCore txt = some (treeMod t c.code) := by
  rw [CoreWat.textCore, sexpWatFullExec_renderModule_ctreeLowered t c h, Option.bind_some,
    parseSupported_ctreeWaxTree]

/-- The same through `Source.module?`. -/
theorem sourceModule_of_renderModule_ctreeLowered (t : IntType) (c : CTree t) {txt : String}
    (h : Wat.renderModule .plain (ctreeLowered t c) = .ok txt) :
    ((sexpWatFullExec? .core3 txt).bind fun x => (Source.module? x).map Subtype.val) =
      some (treeMod t c.code) := by
  rw [sexpWatFullExec_renderModule_ctreeLowered t c h, Option.bind_some, module_ctreeWaxTree]

/-- The native renderer succeeds with the exact text, and that text reads back. -/
theorem plainReadback_ctreeLowered (t : IntType) (c : CTree t) :
    Wat.renderModule .plain (ctreeLowered t c) = .ok (oneFuncText t (flatBodyText c.tcode)) ∧
      CoreWat.textCore (oneFuncText t (flatBodyText c.tcode)) = some (treeMod t c.code) :=
  ⟨renderModule_ctreeLowered_flat t c,
    textCore_of_renderModule_ctreeLowered t c (renderModule_ctreeLowered_flat t c)⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param
