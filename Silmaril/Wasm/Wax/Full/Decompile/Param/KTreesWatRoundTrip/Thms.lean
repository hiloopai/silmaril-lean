module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTrees.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatLayout.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatModule.Thms

/-! # The multi-function WAT round trip: decompile, render, `compileWat`, read back

This file composes theorems that are already proved; it adds no new proof step:
* `decompile_ktreesMod`: the decompiler gives `ktreesAst fs`.
* `compileWat_ktreesAst`: Wax renders it, and production `compileWat` returns
  `ktreesWatText fs`. The body-elaboration witness is discharged there from the depth bound
  (`ktreesElabsTo_of_depth`); no `Task` premise remains.
* `textCore_ktreesWatText`: production `CoreWat.textCore` reads that text back as exactly
  `ktreesMod fs`. The source context is derived from the document.

**Premises**, all explicit:
* `fs.length < 2 ^ 32`;
* distinct export names, which the decompiler and lowering need (the source parser alone does
  not);
* `callsOk fs`;
* every tree's elaboration depth at most `99998`;
* every export name under `2 ^ 32` UTF-8 bytes.

Export names may otherwise be any strings. The result is equality of Core modules; it makes no
binary or validation claim beyond the cited theorems.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Decompile, render, `compileWat`, read back**, for any bounded KTree profile. -/
theorem decompile_compileWat_readback_ktrees (fs : List (String × KFn))
    (hlen : fs.length < 2 ^ 32) (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99998) (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32) :
    ∃ s, Convert.decompile (ktreesMod fs) = .ok (ktreesAst fs) ∧
      Render.render (ktreesAst fs) = .ok s ∧
      Pipeline.compileWat {} .plain s.toUTF8 = .ok (ktreesWatText fs) ∧
      CoreWat.textCore (ktreesWatText fs) = some (ktreesMod fs) :=
  have ⟨s, hr, hc⟩ := compileWat_ktreesAst fs hlen hnd hcalls hd
  ⟨s, decompile_ktreesMod fs hlen hnd hcalls, hr, hc, textCore_ktreesWatText fs hlen hcalls hn⟩

/-- **The round trip** as one `Option` computation: decompile, render, `compileWat` and
`textCore` return `ktreesMod fs`. -/
theorem roundTrip_ktrees (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99998) (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32) :
    ((Convert.decompile (ktreesMod fs)).toOption.bind fun a =>
      (Render.render a).toOption.bind fun s =>
        (Pipeline.compileWat {} .plain s.toUTF8).toOption.bind CoreWat.textCore) =
      some (ktreesMod fs) := by
  obtain ⟨s, h1, h2, h3, h4⟩ := decompile_compileWat_readback_ktrees fs hlen hnd hcalls hd hn
  rw [h1, Except.toOption, Option.bind_some, h2, Except.toOption, Option.bind_some, h3,
    Except.toOption, Option.bind_some, h4]

end Silmaril.Wasm.Wax.Full.Decompile.Param
