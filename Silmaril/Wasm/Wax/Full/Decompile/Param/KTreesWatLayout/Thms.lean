module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatLayout.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesCompileWat.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PreLayout.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesWatLayout

/-! # Wax's native `.plain` layout of the multi-function KTree model

**Pre-layout** (`preLayout_ktreesLowered`). Before laying out lines, `Wat.renderModule .plain`
does four things, and here each leaves `ktreesLowered fs` unchanged for every `fs`:
* it refuses any `(@if …)`, and there is none;
* it runs `SugarExpand.expandChecked`;
* it runs `Resolve.declareRefs`. No body has a `ref.func`, so nothing is declared;
* it runs `Aliases.expand`.

The body facts are `PreLayout.BodyFixed`, extended to `call x`. Each type field and each
function field, under any export name, is fixed by every pass.

**Layout** (`renderModule_ktreesLowered`). Take `fs.length < 2 ^ 32` and `callsOk fs`. Then
the printer succeeds and its output is exactly `ktreesWatText fs` (`KTreesWatLayout.Defs`):
* the two type fields' lines;
* for each function, its head lines (export name and type), one flat line per body instruction,
  and `)`.

Every body instruction is a flat single line at depth `1` (`flatAt_ktcode`):
* `local.get`, the integer constants and the binary operators, by the existing `FlatLineLex`
  lemmas;
* `call $f_j`, a plain word of at most 23 characters for `j < 10 ^ 20`. It fits the margin.

**Production `compileWat`** (`compileWat_ktreesAst`). With #9253, `Pipeline.compileWat {} .plain`
on the decompiler's rendering of `ktreesAst fs` returns exactly `.ok (ktreesWatText fs)`. The
premises are:
* the index bound;
* distinct names;
* `callsOk`;
* the depth bound.

**Not claimed.** No read-back (`CoreWat.textCore`) of this text. That is the next, separate
increment. No production code is changed.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The pre-layout stage of `renderModule .plain` is the identity on `ktreesLowered fs`. -/
theorem preLayout_ktreesLowered (fs : List (String × KFn)) :
    (do Aliases.expand (Resolve.declareRefs
        (← SugarExpand.expandChecked (ktreesLowered fs)))) = .ok (ktreesLowered fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesWatLayout.preLayout_ktrees fs

/-- Every body instruction is one flat line at depth `1`, named calls included. -/
theorem flatAt_ktcode {t : Silmaril.Wasm.IntType} (n : Nat) (hn : n ≤ 10 ^ 20) (c : KTree t)
    (hc : c.callsBelow n = true) : ∀ i ∈ c.tcode, FlatAt 1 i (kWords i) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesWatLayout.flatAt_ktcode n hn c hc

/-- **The layout**: the native `.plain` printer succeeds with exactly `ktreesWatText fs`. -/
theorem renderModule_ktreesLowered (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hcalls : callsOk fs = true) :
    Wat.renderModule .plain (ktreesLowered fs) = .ok (ktreesWatText fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesWatLayout.renderModule_ktreesLowered fs hlen hcalls

/-- **Production `compileWat`** on the rendered profile returns exactly `ktreesWatText fs`. -/
theorem compileWat_ktreesAst (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99998) :
    ∃ s, Render.render (ktreesAst fs) = .ok s ∧
      Pipeline.compileWat {} .plain s.toUTF8 = .ok (ktreesWatText fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesWatLayout.compileWat_ktreesAst fs hlen hnd hcalls hd

end Silmaril.Wasm.Wax.Full.Decompile.Param
