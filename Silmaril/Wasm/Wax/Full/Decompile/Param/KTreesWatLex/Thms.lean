module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatLex.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatLayout.Thms
public import Silmaril.Formats.SExp.EncodingWatFullLexer
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesWatLex
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesWatLayout

/-! # The production reader brackets Wax's multi-function `.plain` text into its document

This is the lexing and bracketing half of the multi-function WAT read-back. It makes no
`parseSupported?` or module claim.

**The statement** (`sexpWatFullExec_ktreesWatText`). The production reader
`sexpWatFullExec? .core3`, as `CoreWat.textCore` runs it, reads `ktreesWatText fs` as exactly
`ktreesDoc fs`: one tree per type field, then one tree per function. Each function tree has its
head items and the word atoms of its body lines. The premises are:
* `fs.length < 2 ^ 32` and `callsOk fs`, so every body line is flat (`KTreesWatLayout`);
* every export name below `2 ^ 32` UTF-8 bytes. That is the lexer's own `u32` guard on string
  atoms; any characters are allowed, with quotes, backslashes, controls and non-ASCII spelled
  by Wax's escapes.

`sexpWatFullExec_renderModule_ktreesLowered` states the same for whatever text the native
printer returns on `ktreesLowered fs`.

**How.**
* The text is a list of pieces for the full lexer `lexGoFull`: whitespace, parentheses, plain
  words, and the export name as a quoted byte string (#9266's `lexFull_quote`).
* Every function's head is exactly two lines. The one-line form is always wider than the
  margin, so the layout does not depend on the export name's length.
* The tokens bracket to the trees by `OpTreeWaxLex.brackets_elems`.
* `sexpWatFullExec?` returns its first successful reader's tree. That tree is the full lexer's
  tree because the WAT grammar is functional (`sexpWat_functional`), and both readers are sound
  for it.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat

/-- **The production reader** on the multi-function text. -/
theorem sexpWatFullExec_ktreesWatText (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hcalls : callsOk fs = true) (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32) :
    sexpWatFullExec? .core3 (ktreesWatText fs) = some (ktreesDoc fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesWatLex.sexpWatFullExec_text fs
    (Proofs.Wasm.Wax.Full.Decompile.Param.KTreesWatLayout.flat_of_callsOk fs hlen hcalls) hn hlen

/-- The same for the native printer's own output on `ktreesLowered fs`. -/
theorem sexpWatFullExec_renderModule_ktreesLowered (fs : List (String × KFn))
    (hlen : fs.length < 2 ^ 32) (hcalls : callsOk fs = true)
    (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32) {txt : String}
    (h : Wat.renderModule .plain (ktreesLowered fs) = .ok txt) :
    sexpWatFullExec? .core3 txt = some (ktreesDoc fs) := by
  rw [renderModule_ktreesLowered fs hlen hcalls] at h
  cases h
  exact sexpWatFullExec_ktreesWatText fs hlen hcalls hn

end Silmaril.Wasm.Wax.Full.Decompile.Param
