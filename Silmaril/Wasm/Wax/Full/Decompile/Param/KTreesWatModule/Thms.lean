module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatModule.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatLex.Thms
public import Silmaril.Wasm.Wax.Full.CoreWat.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesWatModule

/-! # The source-WAT read-back of Wax's multi-function `.plain` text

This is the module step of the multi-function source parse. It composes the field step
(`KTreesField`) inside production `Source.module?`, and then `parseSupported?` and
`CoreWat.textCore`.

Production `module?` on the document `ktreesDoc fs` runs these steps, each a separate lemma in
`Silmaril.Proofs.…ParamKTreesWatModule`:
* **Fields** (`moduleFields_ktreesDoc`). The document is not one `(module …)`, so its fields
  are its items: both type fields, then every function field in index order. There are no
  imports.
* **Context assembly** (`provisional_k`). The hint pass runs in any context. Each type field
  contributes its name `$t_k` and its function type, and function `i`'s field contributes
  `$f_i`. They concatenate to `kCtx n` (`concat_kCtx`), with `n = fs.length`:
  * types `[$t_0, $t_1]`;
  * functions `kFuncNames n`;
  * no implicit types, since every body token is quiet.
* **Both `field?` passes** (`fields_kCtx`) run in `kCtx n`, using `KTreesField.field_kFnTree`.
  Its source checks hold there:
  * the names `$t_0`, `$t_1` and their function types;
  * no enclosing locals;
  * functions `kFuncNames n` with `n ≤ 2 ^ 32`;
  * every call below `n`;
  * the parameters' context well formed.

  The first pass's results assemble `kCtx n` again (`refined_k`), so the fixed-point check
  `hI` holds.
* **Validity guards of `module?`**:
  * `kCtx n` is well formed (`kCtx_ok`). The function names are distinct because `funcName` is
    injective.
  * `orderedAfter` holds because there are no imports (`ordered_k`).
  * There is no start declaration (`startCount_k`).
* **Named indices** (`resolve_k`). `resolve` turns function `i`'s self-export into
  `export ⟨name, func i⟩`.
* **Assembly** (`build_k`). `build` gives exactly `ktreesMod fs`:
  * the two types;
  * the functions in order;
  * the exports in order, each name exactly the decoded export bytes.

The canonical fast path rejects the document (`parseCanonical_k`). So `parseSupported?` returns
`module?`'s result.

**Hypotheses of the end-to-end theorem.**
* `fs.length < 2 ^ 32`.
* `callsOk fs`. Only its target-existence half `callsBelow` is used by the parser; the lexer
  and layout steps use the rest.
* Every export name has fewer than `2 ^ 32` UTF-8 bytes. This is the lexer's bound.

Export names may be any strings. They are not required to be distinct. The source parser does
not check that, and `ktreesMod fs` then carries the duplicate exports as they are. Whether such
a module validates is a separate question.

No production code is changed.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Formats.SExpEncoding.Wat

/-- **`module?`** reads the document as exactly `ktreesMod fs`. -/
theorem module_ktreesDoc (fs : List (String × KFn)) (hn : fs.length ≤ 2 ^ 32)
    (hc : ∀ p ∈ fs, p.2.2.callsBelow fs.length = true) :
    (Source.module? (ktreesDoc fs)).map Subtype.val = some (ktreesMod fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesWatModule.module_k fs hn hc

/-- **`parseSupported?`**: the canonical path rejects the document; `module?` reads it. -/
theorem parseSupported_ktreesDoc (fs : List (String × KFn)) (hn : fs.length ≤ 2 ^ 32)
    (hc : ∀ p ∈ fs, p.2.2.callsBelow fs.length = true) :
    parseSupported? (ktreesDoc fs) = some (ktreesMod fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesWatModule.parseSupported_k fs hn hc

/-- **The read-back**: production `CoreWat.textCore` reads Wax's multi-function `.plain` text
as exactly `ktreesMod fs`. -/
theorem textCore_ktreesWatText (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hcalls : callsOk fs = true) (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32) :
    CoreWat.textCore (ktreesWatText fs) = some (ktreesMod fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesWatModule.textCore_k fs hlen hcalls hn

/-- The same for the native printer's own output on `ktreesLowered fs`. -/
theorem textCore_renderModule_ktreesLowered (fs : List (String × KFn))
    (hlen : fs.length < 2 ^ 32) (hcalls : callsOk fs = true)
    (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32) {txt : String}
    (h : Wat.renderModule .plain (ktreesLowered fs) = .ok txt) :
    CoreWat.textCore txt = some (ktreesMod fs) := by
  rw [renderModule_ktreesLowered fs hlen hcalls] at h
  cases h
  exact textCore_ktreesWatText fs hlen hcalls hn

end Silmaril.Wasm.Wax.Full.Decompile.Param
