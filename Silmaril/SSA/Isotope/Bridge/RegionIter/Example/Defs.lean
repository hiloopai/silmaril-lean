module

public import Silmaril.SSA.Isotope.LambdaSSA.Typing.Defs

/-! # A nested native region with a cross-level back edge

`nested`: an outer CFG with one block `B` (parameter `unit + unit`, one exit
`unit`). The entry jumps to `B` with `inl ()`. The body of `B` is itself a
CFG with one inner block `I` (parameter `unit`):
- the inner entry cases on `B`'s parameter: `inl` jumps to `I`, `inr` exits
  through the outer exit;
- `I` jumps back to the outer block `B` with `inr ()`, a back edge that
  crosses the inner CFG boundary.

Run: `B(inl ())`, `I(())`, `B(inr ())`, exit `0` with `()`.
-/

@[expose] public section

namespace Silmaril.Isotope.Morphism.SSAIter.Example

open LambdaSSA (Region Tm)

variable (Φ : Type)

/-- The inner CFG, the body of the outer block. Labels inside it: `0` the
inner block, `1` the outer block, `2` the outer exit. -/
def innerCfg : Region Φ :=
  .cfg (.case (.var 0) (.br 0 .unit) (.br 2 .unit)) 1 (fun _ => .br 1 (.inr .unit))

/-- The outer CFG. -/
def nested : Region Φ :=
  .cfg (.br 0 (.inl .unit)) 1 (fun _ => innerCfg Φ)

end Silmaril.Isotope.Morphism.SSAIter.Example
