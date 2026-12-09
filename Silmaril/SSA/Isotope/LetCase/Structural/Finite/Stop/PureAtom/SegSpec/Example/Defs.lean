module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SegSpec.Defs

/-! # Repeated keys after a request

`find, peek, look : atom → atom + unit` are declared pure; `relay : atom →
atom` and `send : atom → unit` are requests. Over one input atom `x`:

- `progA`: `find(x)`; on `inl a`, `r ← relay(a)`. The later segment tests
  `peek(r)`, and on `inl c` it tests `find(x)` again: a repeat below a
  fresh later case. On its `inl a'` it sends `a'`. `progA'` sends `x`
  there instead.
- `progC`: `find(x)`; on `inl a`, `r ← relay(a)`. The later segment tests
  `look(x)`, sending its payload `b` or `a`. `progC'` sends `a` on both
  branches.
- `progD`: tests `find(x)`, then `look(x)` on `inl a`, before
  `r ← relay(a)`, and sends `b` or `a` after it. In the common basis of
  `progC` and `progD`, `look(x)` is pinned before the request, so the later
  `look(x)` of `progC` repeats a basis-added key.

None of the later keys mentions the reply in a way `UsesTop` or a rank
discipline would require.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SegSpec.Example

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

inductive SsOp where
  | find
  | peek
  | look
  | relay
  | send
  deriving DecidableEq

instance : HasTy SsOp (Ty Unit) where
  src _ := .base ()
  trg
    | .relay => .base ()
    | .send => .unit
    | _ => .coprod (.base ()) .unit

instance : HasEff SsOp Bool where
  eff
    | .relay => true
    | .send => true
    | _ => false

abbrev oneAtom : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.base ())
abbrev ansTy : Ty Unit := .coprod (.base ()) .unit

theorem find_trg : instrTrg (τ := Ty Unit) SsOp.find = ansTy := rfl
theorem peek_trg : instrTrg (τ := Ty Unit) SsOp.peek = ansTy := rfl
theorem look_trg : instrTrg (τ := Ty Unit) SsOp.look = ansTy := rfl

/-- Terminal request spines. -/
noncomputable abbrev KS : LeafKit SsOp (Ty.unit : Ty Unit) :=
  spineKit (α := Unit) (Φ := SsOp) (C := Ty.unit) (false : Bool)
/-- A return, or one request followed by any pure tests and spines. -/
noncomputable abbrev KO : LeafKit SsOp (Ty.unit : Ty Unit) := oneKit KS (false : Bool)

section Leaves

variable {n : Nat} {Θ : BoundCtx (Ty Unit) n}

/-- `send(j); ()`. -/
def sendLeaf (j : Fin n) (hj : Θ.get j = .base ()) : SpineLeaf SsOp Θ .unit :=
  ⟨.step .send (.var j () hj) .done, .unit, .unit⟩

/-- `()`. -/
def doneLeaf : SpineLeaf SsOp Θ .unit := ⟨.done, .unit, .unit⟩

/-- Return `()`. -/
def unitBody : LeafBody SsOp Θ .unit := ⟨.unit, .unit⟩

end Leaves

def findX : Query SsOp oneAtom := ⟨.find, .var 0 () rfl⟩
def lookX : Query SsOp oneAtom := ⟨.look, .var 0 () rfl⟩

/-- `find(x)`. -/
def segF : TestTree SsOp oneAtom oneAtom := .node findX find_trg .leaf .leaf

/-- `find(x)`, then `look(x)` on `inl`. -/
def segFL : TestTree SsOp oneAtom oneAtom :=
  .node findX find_trg (.node lookX look_trg .leaf .leaf) .leaf

abbrev c1 : BoundCtx (Ty Unit) 2 := oneAtom.snoc (.base ())
abbrev c2 : BoundCtx (Ty Unit) 3 := c1.snoc (.base ())

/-- After `r ← relay(a)`: `peek(r)`, and `find(x)` again on `inl`. -/
def segA : TestTree SsOp c2 c2 :=
  .node ⟨.peek, .var 0 () rfl⟩ peek_trg (.node ⟨.find, .var 2 () rfl⟩ find_trg .leaf .leaf) .leaf

/-- After `r ← relay(a)`: `look(x)`. -/
def segC : TestTree SsOp c2 c2 := .node ⟨.look, .var 2 () rfl⟩ look_trg .leaf .leaf

/-- `r ← relay(a)`; `case peek(r) of inl c ⇒ (case find(x) of inl a' ⇒ send(s) | inr ⇒ ())
| inr ⇒ send(a)`, where `s` is `x` (`sendX`) or `a'`. -/
noncomputable def stepA (sendX : Bool) : ReqStep KS c1 :=
  ⟨.relay, .var 0 () rfl, segA,
    ((if sendX then sendLeaf (Θ := (c2.snoc (.base ())).snoc (.base ())) 4 rfl
        else sendLeaf (Θ := (c2.snoc (.base ())).snoc (.base ())) 0 rfl,
      doneLeaf),
     sendLeaf (Θ := c2.snoc .unit) 2 rfl)⟩

/-- `r ← relay(a)`; `case look(x) of inl b ⇒ send(s) | inr ⇒ send(a)`, where
`s` is `b` (`sendB`) or `a`. -/
noncomputable def stepC (sendB : Bool) : ReqStep KS c1 :=
  ⟨.relay, .var 0 () rfl, segC,
    (if sendB then sendLeaf (Θ := c2.snoc (.base ())) 0 rfl
      else sendLeaf (Θ := c2.snoc (.base ())) 2 rfl,
     sendLeaf (Θ := c2.snoc .unit) 2 rfl)⟩

noncomputable def progA : segF.LFill KO :=
  ((Sum.inr (stepA false) : LeafBody SsOp _ .unit ⊕ _), (Sum.inl unitBody : LeafBody SsOp _ .unit ⊕ _))
noncomputable def progA' : segF.LFill KO :=
  ((Sum.inr (stepA true) : LeafBody SsOp _ .unit ⊕ _), (Sum.inl unitBody : LeafBody SsOp _ .unit ⊕ _))
noncomputable def progC : segF.LFill KO :=
  ((Sum.inr (stepC true) : LeafBody SsOp _ .unit ⊕ _), (Sum.inl unitBody : LeafBody SsOp _ .unit ⊕ _))
noncomputable def progC' : segF.LFill KO :=
  ((Sum.inr (stepC false) : LeafBody SsOp _ .unit ⊕ _), (Sum.inl unitBody : LeafBody SsOp _ .unit ⊕ _))

noncomputable def progD : segFL.LFill KO :=
  (((Sum.inr (⟨.relay, .var 1 () rfl, .leaf, sendLeaf (Θ := c2.snoc (.base ())) 1 rfl⟩ :
        ReqStep KS c2) : LeafBody SsOp _ .unit ⊕ _),
      (Sum.inr (⟨.relay, .var 1 () rfl, .leaf, sendLeaf (Θ := (c1.snoc .unit).snoc (.base ())) 2 rfl⟩ :
        ReqStep KS (c1.snoc .unit)) : LeafBody SsOp _ .unit ⊕ _)),
    (Sum.inl unitBody : LeafBody SsOp _ .unit ⊕ _))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SegSpec.Example
