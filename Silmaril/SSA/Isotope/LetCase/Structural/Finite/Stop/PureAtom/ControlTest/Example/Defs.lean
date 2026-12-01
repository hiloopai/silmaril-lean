module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTest.Defs

/-! # Opposite test orders after a request

`find, look : atom → atom + unit` are declared pure. `relay : atom → atom`
and `send : atom → unit` are requests. Over one input atom `x`, the shared
prefix is

```
case find(x) of
| inl a ⇒ r ← relay(a); leaf
| inr _ ⇒ leaf
```

At the left leaf, slot `0` is the reply `r`, `1` is `a` and `2` is `x`. Each
program tests the reply-keyed `find(r)` and the payload-keyed `look(a)` in
its own order:
- `findLook`: `find(r)` then `look(a)`;
- `lookFind`: `look(a)` then `find(r)`, on both branches;
- `findOnly`: only `find(r)`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTest.Example

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

inductive SegOp where
  | find
  | look
  | relay
  | send
  deriving DecidableEq

instance : HasTy SegOp (Ty Unit) where
  src _ := .base ()
  trg
    | .find => .coprod (.base ()) .unit
    | .look => .coprod (.base ()) .unit
    | .relay => .base ()
    | .send => .unit

instance : HasEff SegOp Bool where
  eff
    | .find => false
    | .look => false
    | .relay => true
    | .send => true

abbrev oneAtom : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.base ())
abbrev payloadCtx : BoundCtx (Ty Unit) 2 := oneAtom.snoc (.base ())
abbrev replyCtx : BoundCtx (Ty Unit) 3 := payloadCtx.snoc (.base ())
abbrev ansTy : Ty Unit := .coprod (.base ()) .unit

theorem find_trg : instrTrg (τ := Ty Unit) SegOp.find = ansTy := rfl
theorem look_trg : instrTrg (τ := Ty Unit) SegOp.look = ansTy := rfl

/-- `case find(x) of inl a ⇒ r ← relay(a); leaf | inr _ ⇒ leaf`. -/
def tree : ControlTree SegOp oneAtom :=
  .node .find (.var 0 () rfl) find_trg (.req .relay (.var 0 () rfl : Symbol payloadCtx _) .leaf) .leaf

/-- `find(r)`. -/
def findR : Query SegOp replyCtx := ⟨.find, .var 0 () rfl⟩

/-- `look(a)`. -/
def lookA : Query SegOp replyCtx := ⟨.look, .var 1 () rfl⟩

def findLook : TestTree SegOp replyCtx replyCtx :=
  .node findR find_trg (.node lookA look_trg .leaf .leaf) .leaf

def lookFind : TestTree SegOp replyCtx replyCtx :=
  .node lookA look_trg (.node findR find_trg .leaf .leaf) (.node findR find_trg .leaf .leaf)

def findOnly : TestTree SegOp replyCtx replyCtx := .node findR find_trg .leaf .leaf

/-- A leaf doing nothing. -/
def done {n : Nat} {Γ : BoundCtx (Ty Unit) n} : LeafBody SegOp Γ .unit := ⟨.unit, .unit⟩

/-- A leaf sending slot `j`. -/
def sendLeaf {n : Nat} {Γ : BoundCtx (Ty Unit) n} (j : Fin n) (hj : Γ.get j = .base ()) :
    LeafBody SegOp Γ .unit :=
  ⟨.op .send (.bv j), .op (f := SegOp.send) (varDerivation j hj)⟩

/-- `findLook` sending the `find(r)` payload whatever `look(a)` answers. -/
def findLookIgnore : TestLeaf SegOp replyCtx .unit :=
  ⟨findLook, ((sendLeaf 1 rfl, sendLeaf 1 rfl), done)⟩

/-- `lookFind` sending the `find(r)` payload on both `look(a)` branches. -/
def lookFindIgnore : TestLeaf SegOp replyCtx .unit :=
  ⟨lookFind, ((sendLeaf 0 rfl, done), (sendLeaf 0 rfl, done))⟩

/-- `findLook` sending the `find(r)` payload when both find an atom. -/
def findLookFound : TestLeaf SegOp replyCtx .unit :=
  ⟨findLook, ((sendLeaf 1 rfl, done), done)⟩

/-- `lookFind` sending the `look(a)` payload when both find an atom. -/
def lookFindLooked : TestLeaf SegOp replyCtx .unit :=
  ⟨lookFind, ((sendLeaf 1 rfl, done), (done, done))⟩

/-- The prefix with `L` after the request and nothing on the right. -/
def fill (L : TestLeaf SegOp replyCtx .unit) : tree.TestFill .unit :=
  (L, ⟨.leaf, done⟩)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTest.Example
