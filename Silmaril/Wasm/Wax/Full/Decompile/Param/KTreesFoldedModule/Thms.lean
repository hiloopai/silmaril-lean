module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesFoldedModule.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesField.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesSpaces.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesFoldedModule

/-! # Folded `KTree` fields and documents through production `field?`, `module?` and
`parseSupported?`

This is the field and module step for folded bodies (#9324). It is about the **generated
S-expression** `ktreesFoldedDoc fs`. No string is parsed, so there is no lexing or `textCore`
claim, and there is no validation claim.

* **The field** (`field_kFnFoldedTree`). Production `field?` reads function `i`'s folded field
  as its declarations. Each source check on the generated body is proved, not assumed:
  * **Header split.** The body's head is `local.get`, a `t.const` keyword, an operator or
    `call`, never a header clause, so `header? "func"` splits it off as the body.
  * **No inline import.** The inline-import read rejects the body.
  * **The function.** The plain `func?` reads it (`KTreesField.field_gen`). The body itself is
    read by `KTreesFolded.expr_ftree`.

  The context hypotheses are those of the flat field, `KTreesField.field_kFnTree`.
* **The hint pass** (`hint_kFnFoldedTree`). In any context it names `$f_i` and adds no implicit
  types. Every token of the nested folded body is quiet.
* **The module** (`module_ktreesFoldedDoc`, `parseSupported_ktreesFoldedDoc`). Production
  `module?` and `parseSupported?` read the folded document as exactly `ktreesMod fs`. They go
  through the module proof of `KTreesWatModule`, now stated for any function-field family
  (`KTreesWatModule.module_gen`): context assembly, both passes, the fixed point, ordering,
  start, `resolve` and `build`. The flat document is its other instance.

**Explicit limits:** `fs.length ≤ 2 ^ 32` and every call below `fs.length`. The `callsOk`
corollary uses `fs.length < 2 ^ 32`. Export names may be any strings. No production code is
changed.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Text.Core

/-- **The folded field** through production `field?`. -/
theorem field_kFnFoldedTree (I : IdCtx) (ts : List (Option String)) (n i : Nat) (f : KFn)
    (name : String) (hT : I.types = some "t_0" :: some "t_1" :: ts)
    (hFT : functionType? I (tyIdx f.1) =
      some ⟨[.num (.int f.1), .num (.int f.1)], [.num (.int f.1)]⟩)
    (hL : I.locals = []) (hFn : I.funcs = kFuncNames n) (hn : n ≤ 2 ^ 32)
    (hc : f.2.callsBelow n = true) (hOk : (I ++ { locals := [some "x_0", some "x_1"] }).Ok) :
    (Source.field? I (kFnFoldedTree i f name)).map Subtype.val =
      some (kFnDecls f name, { funcs := [some (Convert.funcName i)] }, []) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesFoldedModule.field_folded I ts n i f name hT hFT hL
    hFn hn hc hOk

/-- **The hint pass** on the folded field. -/
theorem hint_kFnFoldedTree (R : IdCtx) (i : Nat) (f : KFn) (name : String) :
    Source.fieldHintAt R (kFnFoldedTree i f name) =
      ({ funcs := [some (Convert.funcName i)] }, []) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesFoldedModule.hint_folded R i f name

/-- **`module?`** reads the folded document as exactly `ktreesMod fs`. -/
theorem module_ktreesFoldedDoc (fs : List (String × KFn)) (hn : fs.length ≤ 2 ^ 32)
    (hc : ∀ p ∈ fs, p.2.2.callsBelow fs.length = true) :
    (Source.module? (ktreesFoldedDoc fs)).map Subtype.val = some (ktreesMod fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesFoldedModule.module_folded fs hn hc

/-- **`parseSupported?`**: the canonical path rejects the folded document; `module?` reads it. -/
theorem parseSupported_ktreesFoldedDoc (fs : List (String × KFn)) (hn : fs.length ≤ 2 ^ 32)
    (hc : ∀ p ∈ fs, p.2.2.callsBelow fs.length = true) :
    parseSupported? (ktreesFoldedDoc fs) = some (ktreesMod fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesFoldedModule.parseSupported_folded fs hn hc

/-- The same under the profile's `callsOk`. -/
theorem parseSupported_ktreesFoldedDoc_of_callsOk (fs : List (String × KFn))
    (hlen : fs.length < 2 ^ 32) (hcalls : callsOk fs = true) :
    parseSupported? (ktreesFoldedDoc fs) = some (ktreesMod fs) :=
  parseSupported_ktreesFoldedDoc fs (Nat.le_of_lt hlen)
    (Proofs.Wasm.Wax.Full.Decompile.Param.KTreesWatModule.callsBelow_fs fs hcalls)

end Silmaril.Wasm.Wax.Full.Decompile.Param
