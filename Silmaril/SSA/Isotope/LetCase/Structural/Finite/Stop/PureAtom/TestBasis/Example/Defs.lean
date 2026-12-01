module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestBasis.Defs

/-! # Three lookups in different orders before a request

`find, look, peek : atom → atom + unit` are declared pure and
`send : atom → unit` is a request. Over one input atom `x`:
- `findFirst`: `case find(x) of inl a ⇒ case look(x) of … | inr _ ⇒ case
  peek(x) of …`;
- `lookFirst`: `case look(x) of inl b ⇒ case find(x) of … | inr _ ⇒ leaf`.
  It omits `peek` entirely, and `find` on one path;
- `findPeek`: `case find(x) of inl a ⇒ leaf | inr _ ⇒ case peek(x) of …`.
  It omits `look`.

The union basis of `findFirst` and `lookFirst` has all three keys. Leaves are
terminal request spines whose argument is a selected payload. At the first
leaf of `findFirst`, `a` is slot `1` and `b` is slot `0`; at the first leaf
of `lookFirst`, `a` is slot `0` and `b` is slot `1`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestBasis.Example

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

inductive TriOp where
  | find
  | look
  | peek
  | send
  deriving DecidableEq

instance : HasTy TriOp (Ty Unit) where
  src _ := .base ()
  trg
    | .find => .coprod (.base ()) .unit
    | .look => .coprod (.base ()) .unit
    | .peek => .coprod (.base ()) .unit
    | .send => .unit

instance : HasEff TriOp Bool where
  eff
    | .find => false
    | .look => false
    | .peek => false
    | .send => true

abbrev oneAtom : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.base ())
abbrev ansTy : Ty Unit := .coprod (.base ()) .unit

def findKey : Query TriOp oneAtom := ⟨.find, .var 0 () rfl⟩
def lookKey : Query TriOp oneAtom := ⟨.look, .var 0 () rfl⟩
def peekKey : Query TriOp oneAtom := ⟨.peek, .var 0 () rfl⟩

theorem find_trg : instrTrg (τ := Ty Unit) findKey.op = ansTy := rfl
theorem look_trg : instrTrg (τ := Ty Unit) lookKey.op = ansTy := rfl
theorem peek_trg : instrTrg (τ := Ty Unit) peekKey.op = ansTy := rfl

def findFirst : TestTree TriOp oneAtom oneAtom :=
  .node findKey find_trg (.node lookKey look_trg .leaf .leaf) (.node peekKey peek_trg .leaf .leaf)

def lookFirst : TestTree TriOp oneAtom oneAtom :=
  .node lookKey look_trg (.node findKey find_trg .leaf .leaf) .leaf

def findPeek : TestTree TriOp oneAtom oneAtom :=
  .node findKey find_trg .leaf (.node peekKey peek_trg .leaf .leaf)

/-- `send(j); ()`. -/
def sendLeaf {n : Nat} {Γ : BoundCtx (Ty Unit) n} (j : Fin n) (hj : Γ.get j = .base ()) :
    SpineLeaf TriOp Γ .unit :=
  ⟨.step .send (.var j () hj) .done, .unit, .unit⟩

/-- `()`. -/
def doneLeaf {n : Nat} {Γ : BoundCtx (Ty Unit) n} : SpineLeaf TriOp Γ .unit := ⟨.done, .unit, .unit⟩

/-- `findFirst` sending `a` whatever `look(x)` answers. -/
def findFirstA : findFirst.SFill .unit := ((sendLeaf 1 rfl, sendLeaf 1 rfl), (doneLeaf, doneLeaf))

/-- `findPeek` sending `a`. -/
def findPeekA : findPeek.SFill .unit := (sendLeaf 0 rfl, (doneLeaf, doneLeaf))

/-- `findFirst` sending `a` when `find(x)` and `look(x)` both find atoms. -/
def findFirstSend : findFirst.SFill .unit := ((sendLeaf 1 rfl, doneLeaf), (doneLeaf, doneLeaf))

/-- `lookFirst` sending `b` when `look(x)` and `find(x)` both find atoms. -/
def lookFirstSend : lookFirst.SFill .unit := ((sendLeaf 1 rfl, doneLeaf), doneLeaf)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestBasis.Example
