module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TreeRepeat.Example.Defs

/-! # Repeating a lookup at an internal node

Over one input atom `x`, the shared tree is

```
case find(x) of
| inl a ⇒ case find(x) of
    | inl a' ⇒ case find(a') of
        | inl b ⇒ leaf₁
        | inr _ ⇒ leaf₂
    | inr _ ⇒ leaf₃
| inr _ ⇒ leaf₄
```

The inner `find(x)` repeats the outer key exactly, so `leaf₃` is
unreachable. The deeper key `find(a')` is keyed on the repeated payload.
At `leaf₁`, slot `0` is `b`, `1` is `a'`, `2` is `a` and `3` is `x`. At
`leaf₃`, slot `1` is `a` and slot `2` is `x`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TreePrune.Example

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open AdaptiveAlias.Example
open SumTree.Example
open TreeRepeat.Example (leafCtx)

/-- `case find(a') of …`, keyed on the repeated payload. -/
def deep : SumTree FindOp leafCtx := .node .find (.var 0 () rfl) find_trg .leaf .leaf

/-- `case find(x) of …`, repeating the outer key. -/
def inner : SumTree FindOp innerCtx := .node .find (.var 1 () rfl) find_trg deep .leaf

/-- The tree with an internal repeat of `find(x)`. -/
def tree : SumTree FindOp oneAtom := .node .find (.var 0 () rfl) find_trg inner .leaf

/-- `leaf₁` sends slot `j`; `leaf₃` is `dead`. -/
def fill (j : Fin 4) (hj : (leafCtx.snoc (.base ())).get j = .base ())
    (dead : LeafFill FindOp (innerCtx.snoc .unit) .unit) : tree.Fill .unit :=
  (((plain (SumTree.Example.sendDerivation j hj), plain .unit), dead), plain .unit)

/-- The unreachable leaf sends `x`. -/
def deadSend : LeafFill FindOp (innerCtx.snoc .unit) .unit :=
  plain (SumTree.Example.sendDerivation 2 rfl)

/-- The unreachable leaf does nothing. -/
def deadUnit : LeafFill FindOp (innerCtx.snoc .unit) .unit := plain .unit

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TreePrune.Example
