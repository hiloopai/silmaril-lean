module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeSource.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreePipeline.Defs
public import Silmaril.Wasm.Wax.Full.Conditions.Defs
public import Silmaril.Wasm.Wax.Full.Pipeline.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeCompileWat

/-! # The direct Wax-to-text endpoint on the operator-tree family

**Unconditional (condition-freeness):**
* `occModule_treeAst`: the canonical AST `treeAst t e` has no conditions, for every `t` and `e`.
* `openConds_of_reloc`: a parsed module `p` with `relocModule Loc.dummy p = treeAst t e` has no
  open conditions (`Pipeline.openConds p = []`). This is transferred by
  `Conditions.occModule_reloc_eq_nil`. `parseString_render_treeAst` gives such a `p` for the
  decompiler's rendered source, so `compileWat` takes its condition-free branch (`toWat`).

**Under exactly the existing lowering premise `Task.lowerTree t e`, and no other:**
* `compileWat_render_treeAst_of_lowerTree`: production `Pipeline.compileWat {} .plain` on the
  decompiler's rendered source `s` is Wax's **own** WAT renderer `Wat.renderModule .plain`
  applied to the lowered module `treeLowered t e`, with its error mapped by `.encode`. This is an
  equation with the direct Wax renderer's output, not with the canonical toolkit's text.
* `sharedPoint_of_lowerTree`: the shared point of the two endpoints. From the same parse `p` of
  `s`, lowering gives `treeLowered t e`; `compileWat` renders that module with Wax's renderer;
  and `RoundTrip.compileCore p` resolves the same module to `treeMod t (e.code t)`, whose
  canonical toolkit text round-trips (`treeMod_canonicalReadback`). The two text endpoints share
  `treeLowered t e` and then use different renderers, which are not equated here.

Wax pipeline success is not asserted beyond `Task.lowerTree`, which belongs to the lowering lane.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile

/-- The canonical operator-tree AST has no conditions. -/
theorem occModule_treeAst (t : Silmaril.Wasm.IntType) (e : OpTree) :
    Conditions.occModule (treeAst t e) = [] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeCompileWat.occModule_treeAst t e

/-- A module equal to `treeAst t e` after relocation has no open conditions. -/
theorem openConds_of_reloc {t : Silmaril.Wasm.IntType} {e : OpTree} {p : Module Loc}
    (h : relocModule Loc.dummy p = treeAst t e) : Pipeline.openConds p = [] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeCompileWat.openConds_of_reloc h

/-- **The direct endpoint**: `compileWat {} .plain` on the decompiler's rendered source is Wax's
own `Wat.renderModule .plain` of `treeLowered t e`, under exactly `Task.lowerTree t e`. -/
theorem compileWat_render_treeAst_of_lowerTree (t : Silmaril.Wasm.IntType) (e : OpTree)
    (hL : Task.lowerTree t e) :
    ∃ s, Render.render (treeAst t e) = .ok s ∧
      Pipeline.compileWat {} .plain s.toUTF8 =
        (Wat.renderModule .plain (treeLowered t e)).mapError .encode :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeCompileWat.compileWat_render_treeAst_of t e hL

/-- **The shared point**: from one parse of the rendered source, `compileWat` renders the lowered
module with Wax's renderer and `compileCore` resolves the same lowered module to `treeMod`. -/
theorem sharedPoint_of_lowerTree (t : Silmaril.Wasm.IntType) (e : OpTree)
    (hL : Task.lowerTree t e) :
    ∃ s p, Render.render (treeAst t e) = .ok s ∧ parseString s = .ok p ∧
      Lower.lowerModule p = .ok (treeLowered t e) ∧
      Pipeline.compileWat {} .plain s.toUTF8 =
        (Wat.renderModule .plain (treeLowered t e)).mapError .encode ∧
      RoundTrip.compileCore p = .ok (treeMod t (e.code t)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeCompileWat.sharedPoint_of t e hL

end Silmaril.Wasm.Wax.Full.Decompile.Param
