module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Phase.Defs

/-! # A later test over an earlier slot

`find, peek, look : atom → atom + unit` are declared pure; `relay : atom →
atom` and `send : atom → unit` are requests. Ranks: `look` has rank `1`,
every other operation rank `0`. Over one input atom `x`:

- `progA`: tests `find(x)`. On `inl a` it requests `r ← relay(a)`. The next
  segment tests `look(x)`: a key over the input only, without the reply
  `r`. On `inl b` it sends `b`; otherwise it returns `()`.
- `progB`: first tests `peek(x)`, which `progA` omits, then continues as
  `progA` on both branches. The common basis pins `peek(x)` on the path of
  `progA` too.
- `progC`: as `progA`, but sends `a` instead of `b`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Phase.Example

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

inductive PhOp where
  | find
  | peek
  | look
  | relay
  | send
  deriving DecidableEq

instance : HasTy PhOp (Ty Unit) where
  src _ := .base ()
  trg
    | .relay => .base ()
    | .send => .unit
    | _ => .coprod (.base ()) .unit

instance : HasEff PhOp Bool where
  eff
    | .relay => true
    | .send => true
    | _ => false

/-- `look` has rank `1`; every other operation has rank `0`. -/
def rk : PhOp → Nat
  | .look => 1
  | _ => 0

abbrev oneAtom : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.base ())
abbrev ansTy : Ty Unit := .coprod (.base ()) .unit

theorem find_trg : instrTrg (τ := Ty Unit) PhOp.find = ansTy := rfl
theorem peek_trg : instrTrg (τ := Ty Unit) PhOp.peek = ansTy := rfl
theorem look_trg : instrTrg (τ := Ty Unit) PhOp.look = ansTy := rfl

/-- Leaves at depth `d` with at most `k` further requests. -/
noncomputable abbrev PK (d k : Nat) : LeafKit PhOp (Ty.unit : Ty Unit) :=
  phaseKit (α := Unit) (Φ := PhOp) (C := Ty.unit) (false : Bool) rk d k

section Leaves

variable {n : Nat} {Θ : BoundCtx (Ty Unit) n}

/-- `()`. -/
def unitBody : LeafBody PhOp Θ .unit := ⟨.unit, .unit⟩

/-- Return `()`. -/
noncomputable def ret (d k : Nat) : (PK d (k + 1)).Leaf Θ :=
  (Sum.inl unitBody : LeafBody PhOp Θ .unit ⊕ _)

/-- `send(j); ()` at depth `1`. -/
noncomputable def sendStep (j : Fin n) (hj : Θ.get j = .base ()) :
    ReqStep (PK 2 0) Θ :=
  ⟨.send, .var j () hj, .leaf, (unitBody : LeafBody PhOp _ .unit)⟩

/-- `look(x)` over `x, a, r`, with `x` at index `j`. -/
def lookSeg (j : Fin (n + 1)) (hj : (Θ.snoc (.base ())).get j = .base ()) :
    TestTree PhOp (Θ.snoc (.base ())) (Θ.snoc (.base ())) :=
  .node ⟨.look, .var j () hj⟩ look_trg .leaf .leaf

/-- `r ← relay(a)`; `case look(x) of inl b ⇒ send(s) | inr ⇒ ()`, where `s`
is `b` (`sendB := true`) or `a`. -/
noncomputable def relayStep (ja : Fin n) (ha : Θ.get ja = .base ()) (jx : Fin (n + 1))
    (hx : (Θ.snoc (.base ())).get jx = .base ()) (sendB : Bool) : ReqStep (PK 1 1) Θ :=
  ⟨.relay, .var ja () ha, lookSeg jx hx,
    ((Sum.inr (if sendB then sendStep (Θ := ((Θ.snoc (.base ())).snoc (.base ()))) 0 rfl
        else sendStep (Θ := ((Θ.snoc (.base ())).snoc (.base ()))) ja.succ.succ ha) :
        LeafBody PhOp _ .unit ⊕ ReqStep (PK 2 0) _),
      ret 1 0)⟩

end Leaves

def findX : Query PhOp oneAtom := ⟨.find, .var 0 () rfl⟩
def peekX : Query PhOp oneAtom := ⟨.peek, .var 0 () rfl⟩

/-- `find(x)`. -/
def segF : TestTree PhOp oneAtom oneAtom := .node findX find_trg .leaf .leaf

/-- `peek(x)`, then `find(x)` on both branches. -/
def segPF : TestTree PhOp oneAtom oneAtom :=
  .node peekX peek_trg (.node findX find_trg .leaf .leaf) (.node findX find_trg .leaf .leaf)

abbrev c1 : BoundCtx (Ty Unit) 2 := oneAtom.snoc (.base ())

/-- The later key `look(x)` over `x, a, r`. -/
def lookKey : Query PhOp (c1.snoc (.base ())) := ⟨.look, .var 2 () rfl⟩

noncomputable def stepA : ReqStep (PK 1 1) c1 := relayStep 0 rfl 2 rfl true
noncomputable def stepC : ReqStep (PK 1 1) c1 := relayStep 0 rfl 2 rfl false

noncomputable def progA : segF.LFill (PK 0 2) :=
  ((Sum.inr stepA : LeafBody PhOp _ .unit ⊕ _), ret 0 1)

noncomputable def progC : segF.LFill (PK 0 2) :=
  ((Sum.inr stepC : LeafBody PhOp _ .unit ⊕ _), ret 0 1)

/-- The `progB` leaf after `peek(x)`, whatever it answers, and `find(x) = inl a`. -/
noncomputable def leafB {X : Ty Unit} : (PK 0 2).Leaf ((oneAtom.snoc X).snoc (.base ())) :=
  (Sum.inr (relayStep 0 rfl 3 rfl true) : LeafBody PhOp _ .unit ⊕ _)

noncomputable def progB : segPF.LFill (PK 0 2) :=
  ((leafB, ret 0 1), (leafB, ret 0 1))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Phase.Example
