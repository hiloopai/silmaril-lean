module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SegSpec.Defs

/-! # A deeper repeat of a key pinned after the first request

`find, look : atom → atom + unit` are declared pure; `relay : atom → atom`
and `send : atom → unit` are requests. Ranks: `look` has rank `1`, every
other operation rank `0`. Over one input atom `x`, three test segments
around two requests:

- `progQ`: `find(x)`; on `inl a`, `r₁ ← relay(a)`; then `find(r₁)`, and on
  `inl b` it tests `look(x)`; on either branch `r₂ ← relay(b)`, then send
  `look`'s payload `c` or `b`. It is a ranked-phase program of bound `3`.
- `progP true`: as `progQ`, but `look(x)` is tested only after the second
  request: `r₂ ← relay(b)`; `case look(x) of inl c ⇒ send(c) | inr ⇒
  send(b)`. In the common basis of `progP` and `progQ` at the second
  segment, `look(x)` is pinned only after the first request, so the
  `look(x)` of `progP`'s third segment is a deeper repeat. It is not a
  ranked-phase program: `look` has rank `1` at depth `2`, and does not
  mention `r₂`.
- `progP false`: sends `b` on both branches of the later `look(x)`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeepRecall.Example

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

inductive DrOp where
  | find
  | look
  | relay
  | send
  deriving DecidableEq

instance : HasTy DrOp (Ty Unit) where
  src _ := .base ()
  trg
    | .relay => .base ()
    | .send => .unit
    | _ => .coprod (.base ()) .unit

instance : HasEff DrOp Bool where
  eff
    | .relay => true
    | .send => true
    | _ => false

/-- `look` has rank `1`; every other operation has rank `0`. -/
def rk : DrOp → Nat
  | .look => 1
  | _ => 0

abbrev oneAtom : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.base ())
abbrev ansTy : Ty Unit := .coprod (.base ()) .unit

theorem find_trg : instrTrg (τ := Ty Unit) DrOp.find = ansTy := rfl
theorem look_trg : instrTrg (τ := Ty Unit) DrOp.look = ansTy := rfl

/-- Ranked-phase leaves at depth `d` with at most `k` further requests. -/
noncomputable abbrev PK (d k : Nat) : LeafKit DrOp (Ty.unit : Ty Unit) :=
  phaseKit (α := Unit) (Φ := DrOp) (C := Ty.unit) (false : Bool) rk d k

/-- Leaves after the first request: a return, or a request followed by any
pure tests. -/
noncomputable abbrev KP1 : LeafKit DrOp (Ty.unit : Ty Unit) :=
  orKit (retKit (false : Bool)) (stepKit (false : Bool) (fun _ => True) (PK 2 1))
/-- Root leaves: a return, or a request followed by any pure tests. -/
noncomputable abbrev KP0 : LeafKit DrOp (Ty.unit : Ty Unit) :=
  orKit (retKit (false : Bool)) (stepKit (false : Bool) (fun _ => True) KP1)

section Leaves

variable {n : Nat} {Θ : BoundCtx (Ty Unit) n}

/-- `()`. -/
def unitBody : LeafBody DrOp Θ .unit := ⟨.unit, .unit⟩

/-- `send(j); ()` at depth `2`. -/
noncomputable def sendStep (j : Fin n) (hj : Θ.get j = .base ()) : (PK 2 1).Leaf Θ :=
  (Sum.inr (⟨DrOp.send, .var j () hj, .leaf, (unitBody : LeafBody DrOp _ .unit)⟩ :
    ReqStep (PK 3 0) Θ) : LeafBody DrOp Θ .unit ⊕ _)

end Leaves

def findX : Query DrOp oneAtom := ⟨.find, .var 0 () rfl⟩

/-- `find(x)`. -/
def segF : TestTree DrOp oneAtom oneAtom := .node findX find_trg .leaf .leaf

abbrev c1 : BoundCtx (Ty Unit) 2 := oneAtom.snoc (.base ())
abbrev c2 : BoundCtx (Ty Unit) 3 := c1.snoc (.base ())
abbrev c3 : BoundCtx (Ty Unit) 4 := c2.snoc (.base ())
abbrev c4 : BoundCtx (Ty Unit) 5 := c3.snoc (.base ())

/-- Third segment of `progP`: `look(x)` over `x, a, r₁, b, r₂`. -/
def seg3P : TestTree DrOp c4 c4 := .node ⟨.look, .var 4 () rfl⟩ look_trg .leaf .leaf

/-- `r₂ ← relay(b)`; `case look(x) of inl c ⇒ send(s) | inr ⇒ send(b)`, where
`s` is `c` (`sendC`) or `b`. -/
noncomputable def step2P (sendC : Bool) : ReqStep (PK 2 1) c3 :=
  ⟨.relay, .var 0 () rfl, seg3P,
    (if sendC then sendStep (Θ := c4.snoc (.base ())) 0 rfl else sendStep (Θ := c4.snoc (.base ())) 2 rfl,
     sendStep (Θ := c4.snoc .unit) 2 rfl)⟩

/-- Second segment of `progP`: `find(r₁)`. -/
def seg2P : TestTree DrOp c2 c2 := .node ⟨.find, .var 0 () rfl⟩ find_trg .leaf .leaf

noncomputable def step1P (sendC : Bool) : ReqStep KP1 c1 :=
  ⟨.relay, .var 0 () rfl, seg2P,
    ((Sum.inr (step2P sendC) : LeafBody DrOp _ .unit ⊕ _), (Sum.inl unitBody : LeafBody DrOp _ .unit ⊕ _))⟩

noncomputable def progP (sendC : Bool) : segF.LFill KP0 :=
  ((Sum.inr (step1P sendC) : LeafBody DrOp _ .unit ⊕ _), (Sum.inl unitBody : LeafBody DrOp _ .unit ⊕ _))

/-- Second segment of `progQ`: `find(r₁)`, then `look(x)` on `inl b`. -/
def seg2Q : TestTree DrOp c2 c2 :=
  .node ⟨.find, .var 0 () rfl⟩ find_trg (.node ⟨.look, .var 2 () rfl⟩ look_trg .leaf .leaf) .leaf

noncomputable def step1Q : ReqStep (PK 1 2) c1 :=
  ⟨.relay, .var 0 () rfl, seg2Q,
    (((Sum.inr (⟨.relay, .var 1 () rfl, .leaf, sendStep (Θ := (c3.snoc (.base ())).snoc (.base ())) 1 rfl⟩ :
          ReqStep (PK 2 1) (c3.snoc (.base ()))) : LeafBody DrOp _ .unit ⊕ _),
        (Sum.inr (⟨.relay, .var 1 () rfl, .leaf, sendStep (Θ := (c3.snoc .unit).snoc (.base ())) 2 rfl⟩ :
          ReqStep (PK 2 1) (c3.snoc .unit)) : LeafBody DrOp _ .unit ⊕ _)),
      (Sum.inl unitBody : LeafBody DrOp _ .unit ⊕ _))⟩

noncomputable def progQ : segF.LFill (PK 0 3) :=
  ((Sum.inr step1Q : LeafBody DrOp _ .unit ⊕ _), (Sum.inl unitBody : LeafBody DrOp _ .unit ⊕ _))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeepRecall.Example
