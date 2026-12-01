module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TwoSeg.Defs

/-! # Tests before and after a request

`find, look : atom → atom + unit` are declared pure; `relay : atom → atom`
and `send : atom → unit` are requests. Over one input atom `x`, each program
runs three stages:
- a first segment of tests on `x`;
- `r ← relay(·)`;
- a second segment of tests on the reply `r`, ending in request spines.

- `oneFirst` tests only `find(x)`. After `inl a` it relays `a` and tests
  `find(r)` then `look(r)`, sending the `find(r)` payload `b` whatever
  `look(r)` answers.
- `twoFirst` tests `look(x)` then `find(x)`. After `inl a` it relays `a` and
  tests `look(r)` then `find(r)`, sending `b`.
- `twoFirstX` is `twoFirst` relaying `x` instead of `a`.

Every program relays `x` after `inr`, and then stops.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TwoSeg.Example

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
abbrev ansTy : Ty Unit := .coprod (.base ()) .unit

theorem find_trg : instrTrg (τ := Ty Unit) SegOp.find = ansTy := rfl
theorem look_trg : instrTrg (τ := Ty Unit) SegOp.look = ansTy := rfl

def findX : Query SegOp oneAtom := ⟨.find, .var 0 () rfl⟩
def lookX : Query SegOp oneAtom := ⟨.look, .var 0 () rfl⟩

section Second

variable {n : Nat} {Γ : BoundCtx (Ty Unit) n}

/-- `find(r)`, on the newest slot. -/
def findR : Query SegOp (Γ.snoc (.base ())) := ⟨.find, .var 0 () rfl⟩

/-- `look(r)`, on the newest slot. -/
def lookR : Query SegOp (Γ.snoc (.base ())) := ⟨.look, .var 0 () rfl⟩

/-- `send(j); ()`. -/
def sendLeaf {m : Nat} {Θ : BoundCtx (Ty Unit) m} (j : Fin m) (hj : Θ.get j = .base ()) :
    SpineLeaf SegOp Θ .unit :=
  ⟨.step .send (.var j () hj) .done, .unit, .unit⟩

/-- `()`. -/
def doneLeaf {m : Nat} {Θ : BoundCtx (Ty Unit) m} : SpineLeaf SegOp Θ .unit := ⟨.done, .unit, .unit⟩

/-- `find(r)` then `look(r)`. -/
def findLookR : TestTree SegOp (Γ.snoc (.base ())) (Γ.snoc (.base ())) :=
  .node findR find_trg (.node lookR look_trg .leaf .leaf) .leaf

/-- `look(r)` then `find(r)`. -/
def lookFindR : TestTree SegOp (Γ.snoc (.base ())) (Γ.snoc (.base ())) :=
  .node lookR look_trg (.node findR find_trg .leaf .leaf) (.node findR find_trg .leaf .leaf)

/-- `r ← relay(j)`; `find(r)` then `look(r)`; send `b`. -/
def relayFindLook (j : Fin n) (hj : Γ.get j = .base ()) : ReqLeaf SegOp Γ .unit :=
  ⟨.relay, .var j () hj, findLookR, ((sendLeaf 1 rfl, sendLeaf 1 rfl), doneLeaf)⟩

/-- `r ← relay(j)`; `look(r)` then `find(r)`; send `b`. -/
def relayLookFind (j : Fin n) (hj : Γ.get j = .base ()) : ReqLeaf SegOp Γ .unit :=
  ⟨.relay, .var j () hj, lookFindR, ((sendLeaf 0 rfl, doneLeaf), (sendLeaf 0 rfl, doneLeaf))⟩

/-- `r ← relay(j)`; stop. -/
def relayDone (j : Fin n) (hj : Γ.get j = .base ()) : ReqLeaf SegOp Γ .unit :=
  ⟨.relay, .var j () hj, .leaf, doneLeaf⟩

end Second

/-- `find(x)` only. -/
def findOnly : TestTree SegOp oneAtom oneAtom := .node findX find_trg .leaf .leaf

/-- `look(x)` then `find(x)` on both branches. -/
def lookFind : TestTree SegOp oneAtom oneAtom :=
  .node lookX look_trg (.node findX find_trg .leaf .leaf) (.node findX find_trg .leaf .leaf)

def oneFirst : findOnly.RFill .unit := (relayFindLook 0 rfl, relayDone 1 rfl)

def twoFirst : lookFind.RFill .unit :=
  ((relayLookFind 0 rfl, relayDone 2 rfl), (relayLookFind 0 rfl, relayDone 2 rfl))

def twoFirstX : lookFind.RFill .unit :=
  ((relayLookFind 2 rfl, relayDone 2 rfl), (relayLookFind 2 rfl, relayDone 2 rfl))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TwoSeg.Example
