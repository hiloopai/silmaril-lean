module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reparam.Silent.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Specialize.Defs

/-! # A ranked silent entry: value code and rows-only code

The observational converse needs the entry to be one jump to a visible row.
A silent entry row is inlined into the entry by the ranked contraction. For
each capture valuation, the contracted entry is then closed, operation-free
code that has to be normalized to one jump.

- `isVal t`: `t` is built from variables, `unit`, pairs and injections. After
  substituting constructor values for the variables, it is a constructor
  value.
- `Flat.valCode f`: every operand of `f` is such a term. This is what the
  RTL elaborator emits for call-free code.
- `Flat.rowsOnly f`: every jump of `f` goes to a row, never to an ordered
  exit.

A closed, typed, value-code, rows-only entry is derivably one jump
`br i v` to a row `i` (`Reparam/SilentEntry`), by `letBeta`, `pairBeta` and
`caseBeta` on constructor values.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

variable {Φ : Type}

/-- Variables, `unit`, pairs and injections. -/
def isVal {m : Nat} : LetCase.LocallyNameless.Tm Empty Φ m → Bool
  | .bv _ => true
  | .unit => true
  | .pair a b => isVal a && isVal b
  | .inl a => isVal a
  | .inr a => isVal a
  | _ => false

/-- Every operand is a value term. -/
def Flat.valCode {labels : Nat} : {m : Nat} → Flat Φ labels m → Bool
  | _, .br _ a => isVal a
  | _, .let₁ a k => isVal a && Flat.valCode k
  | _, .let₂ a k => isVal a && Flat.valCode k
  | _, .case e l r => isVal e && Flat.valCode l && Flat.valCode r

/-- Every jump goes to a row, never to an ordered exit. -/
def Flat.rowsOnly {n exits : Nat} : {m : Nat} → Flat Φ (n + exits) m → Bool
  | _, .br i _ => decide (i.val < n)
  | _, .let₁ _ k => Flat.rowsOnly k
  | _, .let₂ _ k => Flat.rowsOnly k
  | _, .case _ l r => Flat.rowsOnly l && Flat.rowsOnly r

/-- The number of flat nodes. -/
def Flat.size {labels : Nat} : {m : Nat} → Flat Φ labels m → Nat
  | _, .br _ _ => 1
  | _, .let₁ _ k => Flat.size k + 1
  | _, .let₂ _ k => Flat.size k + 1
  | _, .case _ l r => Flat.size l + Flat.size r + 1

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
