module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Defs

/-! # Elaborating with an explicit row environment

`elaborateWith rows` is `elaborate` with the block names made a parameter.
`rows p` gives the names a block with parameter register `p` may read; the
parameter itself must be the newest binder (slot `0`). The entry is
elaborated as before, against the capture registers.

- `elaborate` is the default `rows := blockNames`: a block sees only its
  parameter (`elaborate_eq_elaborateWith`, by `rfl`).
- `captureNames captures p := bindName (first captures) p`: a block sees
  its parameter at slot `0` and capture `i` at slot `i + 1`. This matches
  the `FiniteCFG` row context (`captured + 1`). A capture register equal to
  `p` is shadowed by the parameter.
- `elaborateCaptures`: elaboration in capture-exposing mode, where blocks
  may read captured registers directly.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL

universe v w

variable {V K : Type w} {F : Type v} {n : Nat} [DecidableEq V] [DecidableEq K]

/-- `elaborate`, with the block row names supplied. -/
def elaborateWith (rows : V → Names V (n + 1)) (graph : CFG V K F) (exits : List K) (captures : Fin n → V) :
    Option (LambdaSSA.FiniteCFG F graph.blocks.length exits.length n) :=
  let index := labelIndex graph.blocks exits
  (body index (first captures) graph.entry).bind fun entry =>
    (tabulate graph.blocks.length fun i =>
      body index (rows graph.blocks[i].2.param) graph.blocks[i].2.body).map
      fun blocks => ⟨entry, blocks⟩

/-- A block's names in capture-exposing mode: its parameter, then the captures. -/
def captureNames (captures : Fin n → V) (param : V) : Names V (n + 1) :=
  bindName (first captures) param

/-- **Capture-exposing elaboration**: blocks may read the captured registers. -/
def elaborateCaptures (graph : CFG V K F) (exits : List K) (captures : Fin n → V) :
    Option (LambdaSSA.FiniteCFG F graph.blocks.length exits.length n) :=
  elaborateWith (captureNames captures) graph exits captures

end Silmaril.Isotope.Bridge.NamedFlat
