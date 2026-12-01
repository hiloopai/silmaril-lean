module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumTree.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveAlias.Example.Defs

/-! # Two nested lookups with the same operator

This reuses `AdaptiveAlias.Example`: `find : atom → atom + unit` is pure and
`send` is a request, over one input atom `x`. The shared tree is

```
case find(x) of
| inl a ⇒ case find(a) of
    | inl b ⇒ leaf₁
    | inr _ ⇒ leaf₂
| inr _ ⇒ leaf₃
```

The inner key `find(a)` is keyed on the outer payload. At `leaf₁`, slot `0`
is `b`, slot `1` is `a` and slot `2` is `x`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumTree.Example

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open AdaptiveAlias.Example

abbrev innerCtx : BoundCtx (Ty Unit) 2 := oneAtom.snoc (.base ())

/-- The shared tree of two nested `find` cases. -/
def tree : SumTree FindOp oneAtom :=
  .node .find (.var 0 () rfl) find_trg
    (.node .find (.var 0 () rfl : Symbol innerCtx (.base ())) find_trg .leaf .leaf) .leaf

/-- A leaf with no queries. -/
def plain {n : Nat} {Δ : BoundCtx (Ty Unit) n} {t : Tm Empty FindOp n}
    (d : Derivation FindOp Γ₀ Δ t .unit) : LeafFill FindOp Δ .unit :=
  ⟨0, Fin.elim0, t, d⟩

def sendDerivation {n : Nat} {Δ : BoundCtx (Ty Unit) n} (j : Fin n) (hj : Δ.get j = .base ()) :
    Derivation FindOp Γ₀ Δ (.op .send (.bv j)) .unit :=
  .op (f := FindOp.send) (varDerivation j hj)

/-- At `leaf₁` send slot `j`: `0` is the inner payload `b`, `1` the outer
payload `a`. -/
def sendAt (j : Fin 3) (hj : (innerCtx.snoc (.base ())).get j = .base ()) : tree.Fill .unit :=
  ((plain (sendDerivation j hj), plain .unit), plain .unit)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumTree.Example
