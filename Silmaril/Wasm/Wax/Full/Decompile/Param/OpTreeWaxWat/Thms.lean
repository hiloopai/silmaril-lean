module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeResolve.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeCompileWat.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Wat.Module.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeWaxWat

/-! # Wax's own WAT renderer on the lowered operator-tree module

**Unconditional renderer result** (`renderModule_treeLowered`): for every integer type `t` and
every operator tree `e`, Wax's production renderer `Wat.renderModule .plain` succeeds on the
lowered module `treeLowered t e`. No lowering fact is used. The proof goes through each stage of
the plain-mode renderer:
* the `(@if …)` refusal does not fire;
* `SugarExpand.expandChecked`, `Resolve.declareRefs` and `Aliases.expand` are each the identity
  on this module;
* `fieldLines` succeeds, because `plain` renders `local.get` and every integer `binOp`.

The statement is existential in the text: the layout depends on line widths (`margin`), and no
closed form of the text is claimed.

**Composed corollary** (`compileWat_ok_of_lowerTree`), under exactly the existing `Task.lowerTree`
premise: production `compileWat {} .plain` on the decompiler's rendered source **succeeds**, with
the same text that `Wat.renderModule .plain (treeLowered t e)` produces. This combines
`compileWat_render_treeAst_of_lowerTree` with the renderer result.

**Not claimed:**
* that this Wax-rendered text equals the canonical toolkit's text;
* that it reads back through `textCore` to `treeMod`.

Such a read-back would need the concrete, margin-dependent layout for every tree, and a general
theorem for `parseSupported?`'s `Source.module?` fallback on identifier-form WAT (`$t_0`, `$x_k`,
inline exports). Neither exists.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Wax's own WAT renderer succeeds** on every lowered operator-tree module. -/
theorem renderModule_treeLowered (t : Silmaril.Wasm.IntType) (e : OpTree) :
    ∃ s, Wat.renderModule .plain (treeLowered t e) = .ok s :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxWat.renderModule_tree t e

/-- **`compileWat` succeeds on the decompiler's rendered source**, with Wax's rendering of
`treeLowered t e`, under exactly `Task.lowerTree t e`. -/
theorem compileWat_ok_of_lowerTree (t : Silmaril.Wasm.IntType) (e : OpTree)
    (hL : Task.lowerTree t e) :
    ∃ s txt, Render.render (treeAst t e) = .ok s ∧
      Pipeline.compileWat {} .plain s.toUTF8 = .ok txt ∧
      Wat.renderModule .plain (treeLowered t e) = .ok txt :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxWat.compileWat_ok_of t e hL

end Silmaril.Wasm.Wax.Full.Decompile.Param
