module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NestPreLayout.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NestWatLines.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncText.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamNestPreLayout

/-! # The native module layout around a body with nested blocks

`OneFuncText.renderModule_oneFunc` lays out the shared single-function module around a
`BodyFixed` body. `BodyFixed` excludes non-empty blocks (its `preorder` field), so this header
restates that result for the weaker `NestFixed`:

* **Body facts** (`nestFixed_of_bodyFixed`, `nestFixed_append`, `nestFixed_valBlock`).
  `NestFixed` follows from `BodyFixed`, is closed under `++`, and holds for an unlabelled
  integer value block over a `NestFixed` body. Operator-tree code is `NestFixed`
  (`nestFixed_tcode`), and so is the #9457 representative (`nestFixed_rep`).
* **Pre-layout** (`preLayout_oneFunc_nest`). The native printer's pre-layout passes (the
  `(@if …)` refusal, `expandChecked`, `declareRefs`, `Aliases.expand`) return
  `oneFuncLowered t body` unchanged. The header obligations are `PreLayout`'s, independent of
  the body.
* **Layout** (`renderModule_oneFunc_nest`). For a non-empty `NestFixed` body,
  `Wat.renderModule .plain (oneFuncLowered t body)` is the common header, the body exactly as
  `Wat.renderInstrs` prints it at depth `1`, then `)`. Errors in the body's layout propagate
  unchanged.
* **With the nested layout** (`renderModule_oneFunc_nestList`). If the body is also a
  `NestList` at depth `1`, the module text is `oneFuncText t` of the body's rendered lines.

Not claimed: lexing or bracketing the whole module, `Source.module?` or `parseSupported?`,
bytes, validation, or any relation to Wax elaboration or lowering. The body is any `TInstr`
list meeting the stated facts.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Target
open Silmaril.Formats.SExpEncoding

/-! ## Body facts -/

theorem nestFixed_of_bodyFixed {body : List TInstr} (h : BodyFixed body) : NestFixed body :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NestPreLayout.nestFixed_of_bodyFixed h

theorem nestFixed_append {a b : List TInstr} (ha : NestFixed a) (hb : NestFixed b) :
    NestFixed (a ++ b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NestPreLayout.nestFixed_append ha hb

/-- **A value block** over a `NestFixed` body is `NestFixed`. -/
theorem nestFixed_valBlock (t : Silmaril.Wasm.IntType) {body : List TInstr}
    (h : NestFixed body) : NestFixed [valBlock t body] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NestPreLayout.nestFixed_valBlock t h

theorem nestFixed_tcode (t : Silmaril.Wasm.IntType) (e : OpTree) : NestFixed (e.tcode t) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NestPreLayout.nestFixed_tcode t e

theorem nestFixed_rep : NestFixed nestRepBody :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NestPreLayout.nestFixed_rep

/-! ## The module -/

/-- **Pre-layout**: the native printer's pre-layout passes fix the module. -/
theorem preLayout_oneFunc_nest (t : Silmaril.Wasm.IntType) {body : List TInstr}
    (h : NestFixed body) :
    (do Aliases.expand (Resolve.declareRefs
        (← SugarExpand.expandChecked (oneFuncLowered t body)))) =
      .ok (oneFuncLowered t body) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NestPreLayout.preLayout_oneFunc_nest t h

/-- **Layout**: the common header, the body's own rendering, then `)`. -/
theorem renderModule_oneFunc_nest (t : Silmaril.Wasm.IntType) {body : List TInstr}
    (h : NestFixed body) (hne : body ≠ []) :
    Wat.renderModule .plain (oneFuncLowered t body) =
      (Wat.renderInstrs body 1).map (oneFuncText t) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NestPreLayout.renderModule_oneFunc_nest t h hne

/-- **With the nested layout**: the module text, from the body's lines. -/
theorem renderModule_oneFunc_nestList (t : Silmaril.Wasm.IntType)
    {words : TInstr → List String} {body : List TInstr} {ls : List Wat.Line} {ts : List SExp}
    (h : NestFixed body) (hn : NestList words 1 body ls ts) (hne : body ≠ []) :
    Wat.renderModule .plain (oneFuncLowered t body) =
      .ok (oneFuncText t (String.join (ls.map fun l => l.render ++ "\n"))) := by
  rw [renderModule_oneFunc_nest t h hne, renderInstrs_nest hn]; rfl

/-- **The representative's module text.** -/
theorem renderModule_rep :
    Wat.renderModule .plain (oneFuncLowered .i32 nestRepBody) =
      .ok (oneFuncText .i32 (String.join (nestRepLines.map fun l => l.render ++ "\n"))) :=
  renderModule_oneFunc_nestList .i32 nestFixed_rep nestList_rep (by simp [nestRepBody])

end Silmaril.Wasm.Wax.Full.Decompile.Param
