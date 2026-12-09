module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CompileWatSeam.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreePipeline.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLower.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeWaxField.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTree.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTreeCompileWat

/-! # Production `compileWat` on the constant-tree family, from two explicit premises

**Unconditional:**
* `occModule_ctreeAst`: the constant-tree AST `ctreeAst t c` has no conditions, for every integer
  type and tree. So `compileWat` takes its condition-free branch on any parse equal to it up to
  locations (`openConds_of_sameUpToLoc`).

**Under exactly `Task.parseCTree t c` and `Task.lowerCTree t c`, both explicit and undischarged:**
* `Task.parseCTree t c` (parser lane): the production parser returns, from the tokens of the
  rendered source, a module equal to `ctreeAst t c` up to locations.
* `Task.lowerCTree t c` (lowering lane): every module equal to `ctreeAst t c` up to locations
  lowers to the model `ctreeLowered t c`.
* `compileWat_mode_render_ctreeAst_of`: production `Pipeline.compileWat {} mode` on the decompiler's
  rendered source `Render.render (ctreeAst t c)` returns exactly `ctreeWaxText t c`. This goes
  through `compileWat_mode_of_parse_lower` and `renderModule_mode_ctreeLowered`.
* `compileWat_readback_ctree_of`: and `CoreWat.textCore` reads that text back as
  `treeMod t c.code` (#8843).
* `decompile_compileWat_readback_ctree_of`, `roundTrip_ctree_of`: from the module, through
  production `Convert.decompile` (`decompile_ctreeMod`), `Render.render`, `compileWat` and
  `textCore`, the round trip returns `treeMod t c.code`.

This is **not** an unconditional production round trip: both premises are hypotheses of every
statement in that group, and neither is proved here. No lowering driver is restated. The read-back
is the identifier-form text read by the source elaborator, as in #8843; there is no binary or
validation claim.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Conditions

/-- The constant-tree AST has no conditions. -/
theorem occModule_ctreeAst (t : Silmaril.Wasm.IntType) (c : CTree t) :
    occModule (ctreeAst t c) = [] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeCompileWat.occModule_ctreeAst t c

/-- Both upstream printers emit the exact same WAT on the lowered singleton model. -/
theorem renderModule_mode_ctreeLowered (mode : Wat.Mode) (t : Silmaril.Wasm.IntType) (c : CTree t) :
    Wat.renderModule mode (ctreeLowered t c) = .ok (ctreeWaxText t c) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeCompileWat.renderModule_mode_ctreeLowered mode t c

/-- Exact production output on the rendered source in either mode, given parsing and lowering. -/
theorem compileWat_mode_render_ctreeAst_of (mode : Wat.Mode) (t : Silmaril.Wasm.IntType) (c : CTree t)
    (hP : Task.parseCTree t c) (hL : Task.lowerCTree t c) :
    ∃ s, Render.render (ctreeAst t c) = .ok s ∧
      Pipeline.compileWat {} mode s.toUTF8 = .ok (ctreeWaxText t c) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeCompileWat.compileWat_mode_render_ctreeAst_of mode t c hP hL

/-- **`compileWat` on the rendered source**, under `Task.parseCTree t c` and
`Task.lowerCTree t c`: Wax's rendering of the model `ctreeLowered t c`. -/
theorem compileWat_render_ctreeAst_of (t : Silmaril.Wasm.IntType) (c : CTree t)
    (hP : Task.parseCTree t c) (hL : Task.lowerCTree t c) :
    ∃ s, Render.render (ctreeAst t c) = .ok s ∧
      Pipeline.compileWat {} .plain s.toUTF8 = .ok (ctreeWaxText t c) :=
  compileWat_mode_render_ctreeAst_of .plain t c hP hL

/-- **`compileWat`, then read back**, under `Task.parseCTree t c` and `Task.lowerCTree t c`. -/
theorem compileWat_readback_ctree_of (t : Silmaril.Wasm.IntType) (c : CTree t)
    (hP : Task.parseCTree t c) (hL : Task.lowerCTree t c) :
    ∃ s, Render.render (ctreeAst t c) = .ok s ∧
      Pipeline.compileWat {} .plain s.toUTF8 = .ok (ctreeWaxText t c) ∧
      CoreWat.textCore (ctreeWaxText t c) = some (treeMod t c.code) :=
  have ⟨s, hr, hc⟩ := compileWat_render_ctreeAst_of t c hP hL
  ⟨s, hr, hc, textCore_ctreeWaxText t c⟩

/-- **Decompile, render, `compileWat`, read back**, from the module, under `Task.parseCTree t c`
and `Task.lowerCTree t c`. -/
theorem decompile_compileWat_readback_ctree_of (t : Silmaril.Wasm.IntType) (c : CTree t)
    (hP : Task.parseCTree t c) (hL : Task.lowerCTree t c) :
    ∃ a s, Convert.decompile (treeMod t c.code) = .ok a ∧ Render.render a = .ok s ∧
      Pipeline.compileWat {} .plain s.toUTF8 = .ok (ctreeWaxText t c) ∧
      CoreWat.textCore (ctreeWaxText t c) = some (treeMod t c.code) :=
  have ⟨s, hr, hc, hx⟩ := compileWat_readback_ctree_of t c hP hL
  ⟨_, s, decompile_ctreeMod t c, hr, hc, hx⟩

/-- **The round trip**, as one `Option` computation, under `Task.parseCTree t c` and
`Task.lowerCTree t c`: decompile, render, `compileWat` and `textCore` return `treeMod t c.code`. -/
theorem roundTrip_ctree_of (t : Silmaril.Wasm.IntType) (c : CTree t)
    (hP : Task.parseCTree t c) (hL : Task.lowerCTree t c) :
    ((Convert.decompile (treeMod t c.code)).toOption.bind fun a =>
      (Render.render a).toOption.bind fun s =>
        (Pipeline.compileWat {} .plain s.toUTF8).toOption.bind CoreWat.textCore) =
      some (treeMod t c.code) := by
  obtain ⟨a, s, hd, hr, hc, hx⟩ := decompile_compileWat_readback_ctree_of t c hP hL
  rw [hd, Except.toOption, Option.bind_some, hr, Except.toOption, Option.bind_some, hc,
    Except.toOption, Option.bind_some, hx]

end Silmaril.Wasm.Wax.Full.Decompile.Param
