module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesMixedText.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesMixedModule.Thms
public import Silmaril.Wasm.Wax.Full.CoreWat.Defs
public import Silmaril.Formats.SExp.EncodingWatFullLexer
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesMixedText

/-! # The mixed text through the production reader and `CoreWat.textCore`

`ktreesMixedWatText P fs` is an actual **string** whose bodies are spelled by plans `P f`
(`KTreesMixedText.Defs`). The `KMix` grammar is unchanged. Two steps take it back to Core, each
its own theorem:
1. **The production S-expression reader** (`sexpWatFullExec_ktreesMixedWatText`).
   `sexpWatFullExec? .core3` reads the string as exactly the generated document
   `ktreesMixedDoc P fs`. The proof follows the full lexer piece by piece:
   * flat words are `PlainWord`s, from the flat printer's `FlatAt` facts;
   * folded items reuse the folded text's pieces (`KTreesFoldedText`);
   * the export name's quoted, escaped bytes lex back to exactly `name.toUTF8`.

   The tokens bracket into the document's trees, and every tree is proper.
2. **The parser** (`KTreesMixedModule.parseSupported_ktreesMixedDoc`, #9349). Production
   `parseSupported?` reads that document as `ktreesMod fs`.

`textCore_ktreesMixedWatText` composes the two, for every plan assignment `P`. `P` is indexed
by the `KFn` value, so equal functions are spelled alike.

**Explicit limits:**
* `fs.length < 2 ^ 32`;
* `callsOk fs`;
* every export name under `2 ^ 32` UTF-8 bytes.

There is no validation claim. Wax prints bodies flat, so this spelling is not Wax output, and
nothing here covers arbitrary mixed WAT. No production code is changed.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Formats.SExpEncoding.Wat

/-- **The production reader** reads the mixed string as exactly `ktreesMixedDoc P fs`. -/
theorem sexpWatFullExec_ktreesMixedWatText (P : (f : KFn) → KMix f.2)
    (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32) (hcalls : callsOk fs = true)
    (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32) :
    sexpWatFullExec? .core3 (ktreesMixedWatText P fs) = some (ktreesMixedDoc P fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesMixedText.sexpWatFullExec_mixed P fs hlen hcalls hn

/-- **`textCore`** reads the mixed string as exactly `ktreesMod fs`. -/
theorem textCore_ktreesMixedWatText (P : (f : KFn) → KMix f.2) (fs : List (String × KFn))
    (hlen : fs.length < 2 ^ 32) (hcalls : callsOk fs = true)
    (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32) :
    CoreWat.textCore (ktreesMixedWatText P fs) = some (ktreesMod fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesMixedText.textCore_mixed P fs hlen hcalls hn

end Silmaril.Wasm.Wax.Full.Decompile.Param
