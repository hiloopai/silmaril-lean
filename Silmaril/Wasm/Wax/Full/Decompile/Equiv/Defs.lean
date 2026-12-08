module

public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTree.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLowerK.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBodyElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.EBlock.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeElab.Defs

@[expose] public section

/-! # Source equivalence, injectivity and images from production round trips: definitions

This layer is abstract, and reusable for any later fragment of the decompiler. Take:
* a back map `back : β → Except ε α`, from targets to sources (here `RoundTrip.sourcePrefix`:
  decompile, render, parse);
* a compile map `forth : α → Except ε' β`, from sources to targets (here
  `RoundTrip.compileCore`: lower, resolve, Core projection);
* a class `K` of targets, defined **independently** of the two maps.

`RoundTripOn back forth K` says that from every `b` in `K`, `back` reaches a source that
`forth` compiles to `b` itself. It is the shape of the production pipeline theorems
(`pipeline_ctreeMod`, `pipeline_bt`). It is never a per-input assumption: instances are proved
from those theorems, for classes that do not mention the round trip.

* `SameOutput forth a a'`: the source equivalence induced by compilation. `a` and `a'` both
  compile, to the same target. It is an equivalence on the sources that compile.
* `normal? back forth a`: the canonical representative of `a`'s class, `back (forth a)`.

`Equiv.Thms` derives from `RoundTripOn` the image of `forth`, the injectivity of `back` on
`K`, and the normal-form characterization of `SameOutput` over `K`.

**The two production classes** (Core modules, defined by their shape, not by the round trip):
* `ctreeClass t`: `treeMod t c.code` for a constant tree `c` with `c.toK.elabDepth ≤ 99998`;
* `btreeClass t`: `bMod t e` for a rotation-free `e` with `e.depth + 2 ≤ Lower.dispatchFuel`.

Both carry a **fuel bound**, which the production elaboration and lowering need (they stop at
fuel `100000`). It is part of the class, so every coverage claim below is scoped to it; none is
claimed for trees beyond the bound.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Equiv

/-- A round trip on a class `K` of targets: from each target in `K`, `back` reaches a source
that `forth` compiles back to the same target. -/
def RoundTripOn {α β ε ε' : Type} (back : β → Except ε α) (forth : α → Except ε' β)
    (K : β → Prop) : Prop :=
  ∀ b, K b → ∃ a, back b = .ok a ∧ forth a = .ok b

/-- The source equivalence induced by compilation: both compile, to the same target. -/
def SameOutput {α β ε' : Type} (forth : α → Except ε' β) (a a' : α) : Prop :=
  ∃ b, forth a = .ok b ∧ forth a' = .ok b

/-- The canonical representative of a source: the back map of its compiled target. -/
def normal? {α β ε ε' : Type} (back : β → Except ε α) (forth : α → Except ε' β) (a : α) :
    Option α :=
  (forth a).toOption.bind fun b => (back b).toOption

/-- Constant-tree modules within the production fuel bound. -/
def ctreeClass (t : Silmaril.Wasm.IntType) (m : Silmaril.Wasm.Module) : Prop :=
  ∃ c : Param.CTree t, c.toK.elabDepth ≤ 99998 ∧ m = Param.treeMod t c.code

/-- Rotation-free `BTree` modules within the production fuel bound. -/
def btreeClass (t : Silmaril.Wasm.IntType) (m : Silmaril.Wasm.Module) : Prop :=
  ∃ e : Param.BTree, e.NoRot = true ∧ e.depth + 2 ≤ Lower.dispatchFuel ∧ m = Param.bMod t e

end Silmaril.Wasm.Wax.Full.Decompile.Equiv
