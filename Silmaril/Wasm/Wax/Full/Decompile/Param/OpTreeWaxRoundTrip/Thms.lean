module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxModule.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeBytes.Thms

/-! # The production decompile → render → `compileWat` → `textCore` round trip on operator trees

Each statement here composes existing theorems, under exactly the lowering premise
`Task.lowerTree t e` (every module equal to `treeAst t e` up to locations lowers to
`treeLowered t e`). That premise is the open obligation of the lowering lane, and it is **not**
discharged here. Each stage below is the production function:
1. **Decompile:** `Convert.decompile` reads `treeMod t (e.code t)` as `treeAst t e`
   (`decompile_treeMod`). From bytes, `Convert.decompileBytes` does the same for any bytes that
   encode the module (`decompileBytes_treeMod_of_encodes`). The `wax-decompile` tool runs
   `decompileBytes`, then `Render.render`.
2. **Render:** `Render.render` gives the Wax source `s`.
3. **Compile to WAT:** `Pipeline.compileWat {} .plain s.toUTF8 = .ok (waxText t e)`. This stage
   needs `Task.lowerTree t e` (`compileWat_eq_waxText_of_lowerTree`).
4. **Read back:** `CoreWat.textCore` (the production lexer, then `parseSupported?`) reads
   `waxText t e` back as `treeMod t (e.code t)` (`textCore_waxText`, unconditional).

* `decompile_compileWat_readback_of_lowerTree`: from the module, through `Convert.decompile`.
* `decompileBytes_compileWat_readback_of_lowerTree`: from any bytes encoding the module, through
  `Convert.decompileBytes`, as the tool runs it.
* `roundTrip_of_lowerTree`: the whole chain, as one `Option` computation, returns the module it
  started from.

Wax's text is identifier form, read by the source elaborator. Not canonical Core WAT; text
read-back, not validation.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Decompile, render, `compileWat`, read back**, from the module, under `Task.lowerTree t e`. -/
theorem decompile_compileWat_readback_of_lowerTree (t : Silmaril.Wasm.IntType) (e : OpTree)
    (hL : Task.lowerTree t e) :
    ∃ a s, Convert.decompile (treeMod t (e.code t)) = .ok a ∧ Render.render a = .ok s ∧
      Pipeline.compileWat {} .plain s.toUTF8 = .ok (waxText t e) ∧
      CoreWat.textCore (waxText t e) = some (treeMod t (e.code t)) :=
  have ⟨s, hr, hc, hx⟩ := compileWat_readback_of_lowerTree t e hL
  ⟨_, s, decompile_treeMod t e, hr, hc, hx⟩

/-- **From bytes**, as the `wax-decompile` tool runs it: any bytes that encode the module
decompile, render, compile to WAT and read back as the module, under `Task.lowerTree t e`. -/
theorem decompileBytes_compileWat_readback_of_lowerTree {t : Silmaril.Wasm.IntType} {e : OpTree}
    {bytes : ByteArray}
    (he : Silmaril.Wasm.Binary.Core.Encodes bytes.data.toList (treeMod t (e.code t)))
    (hL : Task.lowerTree t e) :
    ∃ a s, Convert.decompileBytes bytes = .ok a ∧ Render.render a = .ok s ∧
      Pipeline.compileWat {} .plain s.toUTF8 = .ok (waxText t e) ∧
      CoreWat.textCore (waxText t e) = some (treeMod t (e.code t)) :=
  have ⟨s, hr, hc, hx⟩ := compileWat_readback_of_lowerTree t e hL
  ⟨_, s, decompileBytes_treeMod_of_encodes he, hr, hc, hx⟩

/-- **The round trip is the identity** on operator-tree modules, under `Task.lowerTree t e`:
decompile, render, `compileWat` and `textCore`, as one `Option` computation. -/
theorem roundTrip_of_lowerTree (t : Silmaril.Wasm.IntType) (e : OpTree)
    (hL : Task.lowerTree t e) :
    ((Convert.decompile (treeMod t (e.code t))).toOption.bind fun a =>
      (Render.render a).toOption.bind fun s =>
        (Pipeline.compileWat {} .plain s.toUTF8).toOption.bind CoreWat.textCore) =
      some (treeMod t (e.code t)) := by
  obtain ⟨a, s, hd, hr, hc, hx⟩ := decompile_compileWat_readback_of_lowerTree t e hL
  rw [hd, Except.toOption, Option.bind_some, hr, Except.toOption, Option.bind_some, hc,
    Except.toOption, Option.bind_some, hx]

end Silmaril.Wasm.Wax.Full.Decompile.Param
