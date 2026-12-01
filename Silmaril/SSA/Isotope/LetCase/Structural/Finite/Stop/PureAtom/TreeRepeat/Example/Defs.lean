module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumTree.Example.Defs

/-! # Repeating both ancestor lookups in a leaf

This reuses the tree of `SumTree.Example`:

```
case find(x) of
| inl a ⇒ case find(a) of
    | inl b ⇒ leaf₁
    | inr _ ⇒ leaf₂
| inr _ ⇒ leaf₃
```

At `leaf₁` both fills run the list `u ← find(x); v ← find(b); w ← find(a)`.
- `find(x)` repeats the outer key and `find(a)` the inner key.
- `find(b)` is new and keyed on the inner payload.

`repeatOuter` then runs `case u of inl c ⇒ send(c) | inr _ ⇒ ()`, and
`repeatInner` runs `case w of inl c ⇒ send(c) | inr _ ⇒ ()`.
In the body, slot `0` is `w`, `1` is `v`, `2` is `u`, `3` is `b`, `4` is `a`
and `5` is `x`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TreeRepeat.Example

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open AdaptiveAlias.Example
open SumTree.Example

abbrev leafCtx : BoundCtx (Ty Unit) 3 := innerCtx.snoc (.base ())

/-- `find(x)`, `find(b)`, `find(a)` at `leaf₁`. -/
def mixed : Fin 3 → Query FindOp leafCtx :=
  Fin.cases ⟨.find, .var 2 () rfl⟩ (Fin.cases ⟨.find, .var 0 () rfl⟩
    (Fin.cases ⟨.find, .var 1 () rfl⟩ Fin.elim0))

/-- Send the left payload of the answer in slot `j`. -/
def sendAnswer (j : Fin 6) : Tm Empty FindOp 6 := .case (.bv j) (.op .send (.bv 0)) .unit

def sendAnswerDerivation (j : Fin 6) (hj : (answerCtx leafCtx mixed).get j = ansTy) :
    Derivation FindOp Γ₀ (answerCtx leafCtx mixed) (sendAnswer j) .unit :=
  .case (varDerivation j hj) (SumTree.Example.sendDerivation 0 rfl) .unit

/-- The mixed list at `leaf₁`, sending the payload of the answer in slot `j`. -/
def mixedAt (j : Fin 6) (hj : (answerCtx leafCtx mixed).get j = ansTy) : tree.Fill .unit :=
  ((⟨3, mixed, sendAnswer j, sendAnswerDerivation j hj⟩, plain .unit), plain .unit)

/-- Send the payload of the repeated outer lookup `u`. -/
abbrev repeatOuter : tree.Fill .unit := mixedAt 2 rfl

/-- Send the payload of the repeated inner lookup `w`. -/
abbrev repeatInner : tree.Fill .unit := mixedAt 0 rfl

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TreeRepeat.Example
