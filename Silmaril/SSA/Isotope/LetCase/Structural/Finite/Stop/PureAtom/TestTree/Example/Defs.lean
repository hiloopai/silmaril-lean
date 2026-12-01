module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestTree.Defs

/-! # Two lookups in opposite orders

`find, look : atom → atom + unit` are declared pure and `send : atom → unit`
is a request, over one input atom `x`. The two programs test the same two
keys in opposite orders, and each omits a test on one path:

```
findFirst:                         lookFirst:
case find(x) of                    case look(x) of
| inl a ⇒ case look(x) of          | inl b ⇒ case find(x) of
    | inl b ⇒ leaf                     | inl a ⇒ leaf
    | inr _ ⇒ leaf                     | inr _ ⇒ leaf
| inr _ ⇒ leaf                     | inr _ ⇒ leaf
```

At the first leaf of `findFirst`, slot `0` is `b` and `1` is `a`; at the
first leaf of `lookFirst`, slot `0` is `a` and `1` is `b`. `findOnly`
tests only `find(x)`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestTree.Example

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

inductive TestOp where
  | find
  | look
  | send
  deriving DecidableEq

instance : HasTy TestOp (Ty Unit) where
  src _ := .base ()
  trg
    | .find => .coprod (.base ()) .unit
    | .look => .coprod (.base ()) .unit
    | .send => .unit

instance : HasEff TestOp Bool where
  eff
    | .find => false
    | .look => false
    | .send => true

abbrev oneAtom : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.base ())
abbrev ansTy : Ty Unit := .coprod (.base ()) .unit

/-- `find(x)`. -/
def findKey : Query TestOp oneAtom := ⟨.find, .var 0 () rfl⟩

/-- `look(x)`. -/
def lookKey : Query TestOp oneAtom := ⟨.look, .var 0 () rfl⟩

theorem find_trg : instrTrg (τ := Ty Unit) findKey.op = ansTy := rfl
theorem look_trg : instrTrg (τ := Ty Unit) lookKey.op = ansTy := rfl

def findFirst : TestTree TestOp oneAtom oneAtom :=
  .node findKey find_trg (.node lookKey look_trg .leaf .leaf) .leaf

def lookFirst : TestTree TestOp oneAtom oneAtom :=
  .node lookKey look_trg (.node findKey find_trg .leaf .leaf) .leaf

def findOnly : TestTree TestOp oneAtom oneAtom := .node findKey find_trg .leaf .leaf

/-- A leaf doing nothing. -/
def done {n : Nat} {Γ : BoundCtx (Ty Unit) n} : LeafBody TestOp Γ .unit := ⟨.unit, .unit⟩

/-- A leaf sending slot `j`. -/
def sendLeaf {n : Nat} {Γ : BoundCtx (Ty Unit) n} (j : Fin n) (hj : Γ.get j = .base ()) :
    LeafBody TestOp Γ .unit :=
  ⟨.op .send (.bv j), .op (f := TestOp.send) (varDerivation j hj)⟩

abbrev twoCtx : BoundCtx (Ty Unit) 3 := (oneAtom.snoc (.base ())).snoc (.base ())

/-- `findFirst` sending slot `j` when both lookups find an atom. -/
def findFirstAt (j : Fin 3) (hj : twoCtx.get j = .base ()) : findFirst.Fill .unit :=
  ((sendLeaf j hj, done), done)

/-- `lookFirst` sending slot `j` when both lookups find an atom. -/
def lookFirstAt (j : Fin 3) (hj : twoCtx.get j = .base ()) : lookFirst.Fill .unit :=
  ((sendLeaf j hj, done), done)

/-- `findFirst` sending `a` whatever `look(x)` answers. -/
def findFirstIgnore : findFirst.Fill .unit := ((sendLeaf 1 rfl, sendLeaf 1 rfl), done)

/-- `findOnly` sending `a`. -/
def findOnlySend : findOnly.Fill .unit := (sendLeaf 0 rfl, done)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestTree.Example
