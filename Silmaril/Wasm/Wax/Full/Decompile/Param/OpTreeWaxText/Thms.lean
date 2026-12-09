module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxText.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeCompileWat.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeWaxText

/-! # The exact layout of Wax's rendering of a lowered operator tree

**Unconditional:**
* **Body layout** (`instrsLines_body`): the production body layout `Wat.instrsLines 1` puts every
  instruction of `e.tcode t` on its own depth-1 line, holding its production `plain` text
  (`bodyLine`). The finite bounds are `leafLine` (both parameters) and `opLine` (both integer
  types and all 13 operators, with both signedness choices). Each is checked by the kernel
  against the production `items`, `fill` and `margin`.
* **Exact rendering** (`renderModule_treeLowered_eq`): Wax's production renderer gives exactly
  `waxText t e`. That is `waxHeader t` (the production type, head and signature lines, which
  depend only on `t`), then one `bodyLine` per instruction, then `)`, each line followed by a
  newline. It strengthens the existential `renderModule_treeLowered`. The margin enters only
  through the finite per-instruction bounds and the fixed header.

**Under exactly `Task.lowerTree t e`:** `compileWat_eq_waxText_of_lowerTree`. Production
`compileWat {} .plain` on the decompiler's rendered source is `.ok (waxText t e)`.

`waxText` is Wax's own rendering. It is not equated with the canonical toolkit's text, and no
read-back of it is claimed here.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Target

/-- A leaf's line: `local.get $x_k` on one line. -/
theorem leafLine (k : Fin 2) :
    Wat.instrLines 1 (.localGet (.id (Decompile.Convert.localName k.val))) =
      .ok [bodyLine (.localGet (.id (Decompile.Convert.localName k.val)))] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxText.leaf_line k

/-- An operator's line: its mnemonic on one line, for both types and every operator. -/
theorem opLine (t : Silmaril.Wasm.IntType) (o : Silmaril.Wasm.IntBinOp) :
    Wat.instrLines 1 (.binOp (tnum t o)) = .ok [bodyLine (.binOp (tnum t o))] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxText.op_line t o

/-- **The body layout**: one `bodyLine` per instruction. -/
theorem instrsLines_body (t : Silmaril.Wasm.IntType) (e : OpTree) :
    Wat.instrsLines 1 (e.tcode t) = .ok ((e.tcode t).map bodyLine) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxText.body_lines t e

/-- **The exact rendering** of every lowered operator tree by Wax's production renderer. -/
theorem renderModule_treeLowered_eq (t : Silmaril.Wasm.IntType) (e : OpTree) :
    Wat.renderModule .plain (treeLowered t e) = .ok (waxText t e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxText.renderModule_tree_eq t e

/-- **`compileWat`'s exact text**, under exactly `Task.lowerTree t e`. -/
theorem compileWat_eq_waxText_of_lowerTree (t : Silmaril.Wasm.IntType) (e : OpTree)
    (hL : Task.lowerTree t e) :
    ∃ s, Render.render (treeAst t e) = .ok s ∧
      Pipeline.compileWat {} .plain s.toUTF8 = .ok (waxText t e) := by
  obtain ⟨s, hr, hc⟩ := compileWat_render_treeAst_of_lowerTree t e hL
  exact ⟨s, hr, by rw [hc, renderModule_treeLowered_eq]; rfl⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param
