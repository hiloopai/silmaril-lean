module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeResolve.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Wat.Module.Defs

@[expose] public section

/-! # The exact Wax WAT text of a lowered operator tree

These name the lines that Wax's production renderer `Wat.renderModule .plain` produces for
`treeLowered t e`. They are built from the production layout functions, not from a separate
printer:

* `waxHeader t`: the type field's lines (`recLines 0`), then the function's head and signature
  lines (`funcHeadLines 0`), then its (empty) locals. They depend only on `t`.
* `bodyLine i`: one line at depth 1 holding the production `Wat.plain` text of instruction `i`.
* `waxLines t e`: the header, one `bodyLine` per instruction of `e.tcode t`, then `)`.
* `waxText t e`: those lines rendered as `renderModule` renders lines, each followed by a
  newline.

This is Wax's own rendering. It is distinct from the canonical toolkit's text, and the two are
not equated.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Target

/-- The type use of `treeLowered`'s function. -/
def treeTypeUse (t : Silmaril.Wasm.IntType) : TTypeUse :=
  (some (.id "t_0"), some { params := #[(some (Decompile.Convert.localName 0), tval t),
    (some (Decompile.Convert.localName 1), tval t)], results := #[tval t] })

/-- The type field's entries of `treeLowered`. -/
def treeTypes (t : Silmaril.Wasm.IntType) : Target.RecType TIdx String :=
  #[(some "t_0",
    { typ := .func { params := #[(none, tval t), (none, tval t)], results := #[tval t] },
      supertype := none, final := true, descriptor := none, describes := none })]

/-- The header lines: the type field, then the function's head, signature and locals. -/
def waxHeader (t : Silmaril.Wasm.IntType) : List Wat.Line :=
  Wat.recLines 0 (treeTypes t) ++
    Wat.funcHeadLines 0 ("func" :: Wat.optId (some "f_0") ++ Wat.exportToks ["run"] ++
      ((treeTypeUse t).1.map fun i => [Wat.paren ["type", Wat.idx i]]).getD [])
      (Wat.sigItems (treeTypeUse t)) ++
    Wat.fillLines 1 []

/-- One body instruction's line: its production `plain` text at depth 1. -/
def bodyLine (i : TInstr) : Wat.Line := ⟨1, (Wat.plain i).toOption.getD ""⟩

/-- All lines of the rendering. -/
def waxLines (t : Silmaril.Wasm.IntType) (e : OpTree) : List Wat.Line :=
  waxHeader t ++ (e.tcode t).map bodyLine ++ [⟨0, ")"⟩]

/-- The rendered text, each line followed by a newline, as `renderModule` joins lines. -/
def waxText (t : Silmaril.Wasm.IntType) (e : OpTree) : String :=
  String.join ((waxLines t e).map fun l => l.render ++ "\n")

end Silmaril.Wasm.Wax.Full.Decompile.Param
