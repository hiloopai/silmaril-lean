module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesField.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatLex.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesSpaces.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSource
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesField

/-! # The source-WAT read of one `KTree` function field

This is the field step of the multi-function source parse. It sits between the body step
(`KTreesSource`) and the module step. It makes no `module?` or `parseSupported?` claim: the
context `I` is a hypothesis here, and the module step must assemble it.

Function `i`'s field in the document is `kFnTree i f name`:
```
(func $f_i (export "name") (type $t_k) (param $x_0 T) (param $x_1 T) (result T) <body>)
```
* **Export bytes** (`exports_k`). The export atom holds `name.toUTF8`'s bytes. Production
  `exports?` decodes them with `Unicode.utf8?` back to exactly `name`. No ASCII restriction.
* **The numeric type use** (`typeUse_k`). Suppose the context's type names start `$t_0`,
  `$t_1` (`hT`). Then `$t_k` resolves to `tyIdx f.1`. The parser checks the explicit
  parameters and result against that type (`hFT`: it is `[T T] → [T]`). It binds the parameter
  names `x_0`, `x_1` and adds no implicit type uses.
* **The field** (`field_kFnTree`). Production `field?` first tries `inlineImportField?`, which
  fails because the body starts with an instruction atom. It then reads the field with the plain
  `func?`. The body is read by `kexpr_srcToks` in the context extended by the parameters. The
  result is `kFnDecls f name`: the function of type `tyIdx f.1` with no locals and code
  `f.2.code`, then its export. The field contributes the function name `$f_i`.
  Its source checks are explicit hypotheses:
  * `hT`, `hFT`: the type names and the function type at `tyIdx f.1`;
  * `hL`: no enclosing locals;
  * `hFn`, `hn`: the function names are `kFuncNames n`, with `n ≤ 2 ^ 32`;
  * `hc`: every call in the body is below `n`;
  * `hOk`: the parameters' context is well formed.
* **The hint pass** (`hint_kFnTree`). In any context, `fieldHintAt` names the function `$f_i`
  and contributes no implicit types. Every body token is quiet: no block, loop, `if`,
  `try_table` or indirect-call keyword.

No production code is changed.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Text.Core
open Silmaril.Formats.SExpEncoding

/-- **Export bytes.** The export atom decodes back to exactly the name. -/
theorem exports_k (name : String) :
    (Source.exports? [listOf [.atom (.sym "export"), .atom (.str name.toUTF8.data.toList)]]).map
      Subtype.val = some [name] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesField.exports_k name

/-- **The numeric type use** of function `i`'s header. -/
theorem typeUse_k (I : IdCtx) (ts : List (Option String)) (i : Nat) (f : KFn) (name : String)
    (body : List SExp) (hT : I.types = some "t_0" :: some "t_1" :: ts)
    (hFT : functionType? I (tyIdx f.1) =
      some ⟨[.num (.int f.1), .num (.int f.1)], [.num (.int f.1)]⟩) :
    (Source.typeUse? I (kFuncHeader i f name body)).map
        (fun tu => (tu.index, tu.parameters, tu.uses)) =
      some (tyIdx f.1, [some "x_0", some "x_1"], []) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesField.typeUse_k I ts i f name body hT hFT

/-- **The field.** Production `field?` reads function `i`'s field as its declarations. -/
theorem field_kFnTree (I : IdCtx) (ts : List (Option String)) (n i : Nat) (f : KFn)
    (name : String) (hT : I.types = some "t_0" :: some "t_1" :: ts)
    (hFT : functionType? I (tyIdx f.1) =
      some ⟨[.num (.int f.1), .num (.int f.1)], [.num (.int f.1)]⟩)
    (hL : I.locals = []) (hFn : I.funcs = kFuncNames n) (hn : n ≤ 2 ^ 32)
    (hc : f.2.callsBelow n = true) (hOk : (I ++ { locals := [some "x_0", some "x_1"] }).Ok) :
    (Source.field? I (kFnTree i f name)).map Subtype.val =
      some (kFnDecls f name, { funcs := [some (Convert.funcName i)] }, []) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesField.field_kFnTree I ts n i f name hT hFT hL hFn
    hn hc hOk

/-- **The hint pass** names function `i` and contributes no implicit types. -/
theorem hint_kFnTree (R : IdCtx) (i : Nat) (f : KFn) (name : String) :
    Source.fieldHintAt R (kFnTree i f name) = ({ funcs := [some (Convert.funcName i)] }, []) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesField.hint_kFnTree R i f name

end Silmaril.Wasm.Wax.Full.Decompile.Param
