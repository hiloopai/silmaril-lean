module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Phase.Defs

/-! # Recalling a pure key after a request

`find, peek : atom → atom + unit` are declared pure; `relay : atom → atom`
and `send : atom → unit` are requests. Over one input atom `x`, each program
tests `find(x)`, and on `inl a` requests `r ← relay(a)`:

- `progA`: then tests `find(x)` again, sends its payload on `inl`, and
  returns on `inr`.
- `progB`: then sends the earlier payload `a`.
- `progC`: then tests `peek(x)`, which it has not tested before. It sends
  its payload `p` on `inl`, and `a` on `inr`.
- `progC'`: as `progC`, but sends `a` on both branches.
- `progD`: tests `peek(x)` before the request, as the common basis with a
  program testing `find(x)` then `peek(x)` would, then sends `p` or `a`.

`progA` and `progC` repeat a pure key after a request without mentioning
the reply, so `ragged_iff` and `phase_iff` do not apply to them directly.
Their programs use `freeKit`, whose next segments may test any pure key.
`progB` and `progD` are `raggedKit` programs of bound `2`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Recall.Example

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

inductive RcOp where
  | find
  | peek
  | relay
  | send
  deriving DecidableEq

instance : HasTy RcOp (Ty Unit) where
  src _ := .base ()
  trg
    | .relay => .base ()
    | .send => .unit
    | _ => .coprod (.base ()) .unit

instance : HasEff RcOp Bool where
  eff
    | .relay => true
    | .send => true
    | _ => false

abbrev oneAtom : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.base ())
abbrev ansTy : Ty Unit := .coprod (.base ()) .unit

theorem find_trg : instrTrg (τ := Ty Unit) RcOp.find = ansTy := rfl
theorem peek_trg : instrTrg (τ := Ty Unit) RcOp.peek = ansTy := rfl

/-- At most one further request. -/
noncomputable abbrev K₁ : LeafKit RcOp (Ty.unit : Ty Unit) :=
  raggedKit (α := Unit) (Φ := RcOp) (C := Ty.unit) (false : Bool) 1
/-- At most two further requests, with fresh later keys. -/
noncomputable abbrev K₂ : LeafKit RcOp (Ty.unit : Ty Unit) :=
  raggedKit (α := Unit) (Φ := RcOp) (C := Ty.unit) (false : Bool) 2
/-- A return, or one request followed by any pure tests and `K₁` leaves. -/
noncomputable abbrev freeKit : LeafKit RcOp (Ty.unit : Ty Unit) :=
  orKit (retKit (false : Bool)) (stepKit (false : Bool) (fun _ => True) K₁)

section Leaves

variable {n : Nat} {Θ : BoundCtx (Ty Unit) n}

/-- `()`. -/
def unitBody : LeafBody RcOp Θ .unit := ⟨.unit, .unit⟩

/-- `send(j); ()`. -/
noncomputable def sendStep (j : Fin n) (hj : Θ.get j = .base ()) : K₁.Leaf Θ :=
  (Sum.inr (⟨RcOp.send, .var j () hj, .leaf, (unitBody : LeafBody RcOp _ .unit)⟩ :
    ReqStep (retKit (C := (Ty.unit : Ty Unit)) (false : Bool)) Θ) : LeafBody RcOp Θ .unit ⊕ _)

/-- Return `()` at bound `1`. -/
noncomputable def ret₁ : K₁.Leaf Θ := (Sum.inl unitBody : LeafBody RcOp Θ .unit ⊕ _)

end Leaves

def findX : Query RcOp oneAtom := ⟨.find, .var 0 () rfl⟩
def peekX : Query RcOp oneAtom := ⟨.peek, .var 0 () rfl⟩

/-- `find(x)`. -/
def segF : TestTree RcOp oneAtom oneAtom := .node findX find_trg .leaf .leaf

/-- `find(x)`, then `peek(x)` on `inl`. -/
def segFP : TestTree RcOp oneAtom oneAtom :=
  .node findX find_trg (.node ⟨.peek, .var 1 () rfl⟩ peek_trg .leaf .leaf) .leaf

abbrev c1 : BoundCtx (Ty Unit) 2 := oneAtom.snoc (.base ())
abbrev c2 : BoundCtx (Ty Unit) 3 := c1.snoc (.base ())

/-- `find(x)` again, over `x, a, r`. -/
def findSeg : TestTree RcOp (c1.snoc (.base ())) (c1.snoc (.base ())) :=
  .node ⟨.find, .var 2 () rfl⟩ find_trg .leaf .leaf

/-- `peek(x)`, over `x, a, r`. -/
def peekSeg : TestTree RcOp (c1.snoc (.base ())) (c1.snoc (.base ())) :=
  .node ⟨.peek, .var 2 () rfl⟩ peek_trg .leaf .leaf

/-- `r ← relay(a)`, then `find(x)` again. -/
noncomputable def stepA : ReqStep K₁ c1 :=
  ⟨.relay, .var 0 () rfl, findSeg,
    (sendStep (Θ := c2.snoc (.base ())) 0 rfl, ret₁)⟩

/-- `r ← relay(a)`, then `peek(x)`; send `p` on `inl` (`sendP := true`) and
`a` otherwise. -/
noncomputable def stepC (sendP : Bool) : ReqStep K₁ c1 :=
  ⟨.relay, .var 0 () rfl, peekSeg,
    (if sendP then sendStep (Θ := c2.snoc (.base ())) 0 rfl
      else sendStep (Θ := c2.snoc (.base ())) 2 rfl,
     sendStep (Θ := c2.snoc .unit) 2 rfl)⟩

noncomputable def progA : segF.LFill freeKit :=
  ((Sum.inr stepA : LeafBody RcOp _ .unit ⊕ _), (Sum.inl unitBody : LeafBody RcOp _ .unit ⊕ _))

noncomputable def progC : segF.LFill freeKit :=
  ((Sum.inr (stepC true) : LeafBody RcOp _ .unit ⊕ _), (Sum.inl unitBody : LeafBody RcOp _ .unit ⊕ _))

noncomputable def progC' : segF.LFill freeKit :=
  ((Sum.inr (stepC false) : LeafBody RcOp _ .unit ⊕ _), (Sum.inl unitBody : LeafBody RcOp _ .unit ⊕ _))

noncomputable def progB : segF.LFill K₂ :=
  ((Sum.inr (⟨.relay, .var 0 () rfl, .leaf, sendStep (Θ := c2) 1 rfl⟩ : ReqStep K₁ c1) :
      LeafBody RcOp _ .unit ⊕ _),
    (Sum.inl unitBody : LeafBody RcOp _ .unit ⊕ _))

noncomputable def progD : segFP.LFill K₂ :=
  (((Sum.inr (⟨.relay, .var 1 () rfl, .leaf, sendStep (Θ := (c2.snoc (.base ()))) 1 rfl⟩ :
        ReqStep K₁ c2) : LeafBody RcOp _ .unit ⊕ _),
      (Sum.inr (⟨.relay, .var 1 () rfl, .leaf, sendStep (Θ := ((c1.snoc .unit).snoc (.base ()))) 2 rfl⟩ :
        ReqStep K₁ (c1.snoc .unit)) : LeafBody RcOp _ .unit ⊕ _)),
    (Sum.inl unitBody : LeafBody RcOp _ .unit ⊕ _))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Recall.Example
