module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesFoldedText.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesFoldedModule.Thms
public import Silmaril.Wasm.Wax.Full.CoreWat.Defs
public import Silmaril.Formats.SExp.EncodingWatFullLexer
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesFoldedText

/-! # The folded text through the production reader and `CoreWat.textCore`

`ktreesFoldedWatText fs` is an actual **string**. Two steps take it back to Core, and each is
its own theorem:
1. **The production S-expression reader** (`sexpWatFullExec_ktreesFoldedWatText`).
   `sexpWatFullExec? .core3` reads the string as exactly the generated document
   `ktreesFoldedDoc fs`. The proof follows the full lexer piece by piece:
   * every word is a `PlainWord`, from the flat printer's own `FlatAt` facts;
   * the export name's quoted, escaped bytes lex back to exactly `name.toUTF8`
     (`lexFull_quote`);
   * every `(` is followed by a mnemonic, never a comment or annotation start.

   The tokens bracket into the folded trees, and every tree is proper.
2. **The parser** (`KTreesFoldedModule.parseSupported_ktreesFoldedDoc`, #9330). Production
   `parseSupported?` reads that document as `ktreesMod fs`.

`textCore_ktreesFoldedWatText` composes the two.

**Explicit limits:**
* `fs.length < 2 ^ 32`;
* `callsOk fs`;
* every export name under `2 ^ 32` UTF-8 bytes (the lexer's string bound).

Export names may otherwise be any strings. There is no validation claim. Wax does not print
this folded spelling; no production code is changed.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Formats.SExpEncoding.Wat

/-- **The production reader** reads the folded string as exactly `ktreesFoldedDoc fs`. -/
theorem sexpWatFullExec_ktreesFoldedWatText (fs : List (String × KFn))
    (hlen : fs.length < 2 ^ 32) (hcalls : callsOk fs = true)
    (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32) :
    sexpWatFullExec? .core3 (ktreesFoldedWatText fs) = some (ktreesFoldedDoc fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesFoldedText.sexpWatFullExec_folded fs hlen hcalls hn

/-- **`textCore`** reads the folded string as exactly `ktreesMod fs`. -/
theorem textCore_ktreesFoldedWatText (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hcalls : callsOk fs = true) (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32) :
    CoreWat.textCore (ktreesFoldedWatText fs) = some (ktreesMod fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesFoldedText.textCore_folded fs hlen hcalls hn

end Silmaril.Wasm.Wax.Full.Decompile.Param
