module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesMixedModule.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesFoldedModule.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesSource.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesMixedModule

/-! # Mixed-body function fields and documents through production `field?`, `module?` and
`parseSupported?`

This lifts the mixed cursor (#9347) to **generated** function fields and documents. Each body
is spelled by a plan `P f : KMix f.2`, so the mixed grammar is unchanged: every node is either a
folded subtree or flat after its operands, in source-order postorder. Nothing here parses text.
There is no lexing, `textCore` or validation claim.

* **The field** (`field_kFnMixedTree`). Production `field?` reads function `i`'s mixed field as
  its declarations. Each source check is proved on the plan's actual tokens, not assumed:
  * **Header split.** The first body item is either a flat instruction atom or a folded item
    headed by an instruction mnemonic, never a header clause, so `header? "func"` splits the
    tokens off as the body.
  * **No inline import.** The inline-import read rejects that item.
  * **The body.** `KTreesMixed.expr_mix` reads it as `f.2.code`.

  The context hypotheses are those of the flat `KTreesField.field_kFnTree`.
* **The hint pass** (`hint_kFnMixedTree`). In any context it names `$f_i` and adds no implicit
  types. Flat tokens are quiet, and folded items are deeply quiet.
* **The module** (`module_ktreesMixedDoc`, `parseSupported_ktreesMixedDoc`). Production
  `module?` and `parseSupported?` read `ktreesMixedDoc P fs` as exactly `ktreesMod fs`, for
  every plan assignment `P`. They go through `KTreesWatModule.module_gen`.
* **The grammar's extremes are the merged documents.** The all-flat plans give `ktreesDoc fs`
  (`ktreesMixedDoc_flat`), and the all-folded plans give `ktreesFoldedDoc fs`
  (`ktreesMixedDoc_fold`).

**Explicit limits:** `fs.length ≤ 2 ^ 32` and every call below `fs.length`. The `callsOk`
corollary uses `fs.length < 2 ^ 32`. No production code is changed.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Text.Core

/-- **The mixed field** through production `field?`. -/
theorem field_kFnMixedTree (P : (f : KFn) → KMix f.2) (I : IdCtx) (ts : List (Option String))
    (n i : Nat) (f : KFn) (name : String) (hT : I.types = some "t_0" :: some "t_1" :: ts)
    (hFT : functionType? I (tyIdx f.1) =
      some ⟨[.num (.int f.1), .num (.int f.1)], [.num (.int f.1)]⟩)
    (hL : I.locals = []) (hFn : I.funcs = kFuncNames n) (hn : n ≤ 2 ^ 32)
    (hc : f.2.callsBelow n = true) (hOk : (I ++ { locals := [some "x_0", some "x_1"] }).Ok) :
    (Source.field? I (kFnMixedTree P i f name)).map Subtype.val =
      some (kFnDecls f name, { funcs := [some (Convert.funcName i)] }, []) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesMixedModule.field_mix I ts n i f name (P f) hT hFT
    hL hFn hn hc hOk

/-- **The hint pass** on the mixed field. -/
theorem hint_kFnMixedTree (P : (f : KFn) → KMix f.2) (R : IdCtx) (i : Nat) (f : KFn)
    (name : String) :
    Source.fieldHintAt R (kFnMixedTree P i f name) =
      ({ funcs := [some (Convert.funcName i)] }, []) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesMixedModule.hint_mix R i f name (P f)

/-- **`module?`** reads the mixed document as exactly `ktreesMod fs`, for every plan
assignment. -/
theorem module_ktreesMixedDoc (P : (f : KFn) → KMix f.2) (fs : List (String × KFn))
    (hn : fs.length ≤ 2 ^ 32) (hc : ∀ p ∈ fs, p.2.2.callsBelow fs.length = true) :
    (Source.module? (ktreesMixedDoc P fs)).map Subtype.val = some (ktreesMod fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesMixedModule.module_mix P fs hn hc

/-- **`parseSupported?`** reads the mixed document as exactly `ktreesMod fs`. -/
theorem parseSupported_ktreesMixedDoc (P : (f : KFn) → KMix f.2) (fs : List (String × KFn))
    (hn : fs.length ≤ 2 ^ 32) (hc : ∀ p ∈ fs, p.2.2.callsBelow fs.length = true) :
    parseSupported? (ktreesMixedDoc P fs) = some (ktreesMod fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesMixedModule.parseSupported_mix P fs hn hc

/-- The same under the profile's `callsOk`. -/
theorem parseSupported_ktreesMixedDoc_of_callsOk (P : (f : KFn) → KMix f.2)
    (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32) (hcalls : callsOk fs = true) :
    parseSupported? (ktreesMixedDoc P fs) = some (ktreesMod fs) :=
  parseSupported_ktreesMixedDoc P fs (Nat.le_of_lt hlen)
    (Proofs.Wasm.Wax.Full.Decompile.Param.KTreesWatModule.callsBelow_fs fs hcalls)

/-- The all-flat plans give the flat document. -/
theorem ktreesMixedDoc_flat (fs : List (String × KFn)) :
    ktreesMixedDoc (fun f => KMix.flat f.2) fs = ktreesDoc fs := by
  simp only [ktreesMixedDoc, ktreesDoc, kFnMixedTree, kFnTree, toks_flat, flatAtoms_ktcode]

/-- The all-folded plans give the folded document. -/
theorem ktreesMixedDoc_fold (fs : List (String × KFn)) :
    ktreesMixedDoc (fun f => KMix.fold f.2) fs = ktreesFoldedDoc fs := rfl

end Silmaril.Wasm.Wax.Full.Decompile.Param
