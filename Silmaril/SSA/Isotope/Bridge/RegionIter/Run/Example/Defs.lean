module

public import Silmaril.SSA.Isotope.LambdaSSA.Defs

/-! # A nested effectful region with a cross-level back edge

`effNested f`: an outer CFG with one block `B` whose body is an inner CFG with
one block `I`.
- The entry jumps to `B` with `inl ()`.
- The inner entry cases on `B`'s parameter: `inl` jumps to `I`, `inr y` exits
  outward with `y`.
- `I` calls the primitive `f` on `()` and jumps back to the outer block `B`
  with `inr` of the reply, crossing the inner CFG boundary.

Run: `B(inl ())`, `I(())`, the call `f ()` with reply `y`, `B(inr y)`, exit
`0` with `y`. `effDirect f` is `let y = f () in br 0 y`.
-/

@[expose] public section

namespace Silmaril.Isotope.Morphism.SSAIter.RunExample

open LambdaSSA (Region Tm)

variable {Φ : Type}

/-- The inner CFG. Labels inside: `0` the inner block, `1` the outer block,
`2` the outer exit. -/
def effInner (f : Φ) : Region Φ :=
  .cfg (.case (.var 0) (.br 0 .unit) (.br 2 (.var 0))) 1
    (fun _ => .let₁ (.op f .unit) (.br 1 (.inr (.var 0))))

/-- The outer CFG. -/
def effNested (f : Φ) : Region Φ :=
  .cfg (.br 0 (.inl .unit)) 1 (fun _ => effInner f)

/-- The same call, with no CFG. -/
def effDirect (f : Φ) : Region Φ :=
  .let₁ (.op f .unit) (.br 0 (.var 0))

end Silmaril.Isotope.Morphism.SSAIter.RunExample
