module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Quotient.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Run.Example.Defs

/-! # Closed polling loops in the one-request fragment

Over the effectful `poll : unit → unit + unit`, with no captured variables:

- `pollBody0` (state `unit`): poll `()`; `inl` continues, `inr y` exits
  with `y`;
- `parityBody0` (state `unit + unit`): the same, flipping a parity bit on
  every `inl` reply.

`oneReq`, `pollK` and `parityK` describe their single steps semantically.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.QuotientExample

open RunExample (PollOp)
open LetCase.Structural.Finite.Stop.PureAtom (CVal CCall CEvent)

local notation "LTm" => LetCase.LocallyNameless.Tm Empty PollOp
local notation "LDer" => LetCase.LocallyNameless.Derivation PollOp (Ctx.nil : Ctx Empty (Ty Unit))
local notation "Un" => (Ty.unit : Ty Unit)

/-- The parity state. -/
abbrev Par : Ty Unit := .coprod .unit .unit

abbrev pollBody0 : LTm 1 := .let₁ (.op .poll .unit) (.case (.bv 0) (.inr .unit) (.inl (.bv 0)))

abbrev parityBody0 : LTm 1 :=
  .let₁ (.op .poll .unit) (.case (.bv 0) (.inr (.case (.bv 2) (.inr .unit) (.inl .unit))) (.inl (.bv 0)))

def pollD0 : LDer ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc Un) pollBody0 (.coprod Un Un) :=
  .let₁ (A := .coprod Un Un) (.op (f := PollOp.poll) .unit) (.case (A := Un) (B := Un) .bv (.inr .unit) (.inl .bv))

def parityD0 : LDer ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc Par) parityBody0 (.coprod Un Par) :=
  .let₁ (A := .coprod Un Un) (.op (f := PollOp.poll) .unit)
    (.case (A := Un) (B := Un) .bv (.inr (.case (A := Un) (B := Un) (.bv (ι := 2)) (.inr .unit) (.inl .unit)))
      (.inl .bv))

/-- Every step polls with `()`. -/
def oneReq {T : Ty Unit} (_ : CVal Unit PollOp T) : CCall Unit PollOp := ⟨.poll, ()⟩

/-- `inl` continues, `inr y` exits with `y`. -/
def pollK (_ : CVal Unit PollOp Un) (e : CEvent Unit PollOp) : CVal Unit PollOp Un ⊕ CVal Unit PollOp Un :=
  match (e.reply : PUnit ⊕ PUnit) with
  | .inl _ => .inr ()
  | .inr y => .inl y

/-- Flip the parity. -/
def flip : CVal Unit PollOp Par → CVal Unit PollOp Par
  | .inl _ => .inr ()
  | .inr _ => .inl ()

/-- `inl` continues with the flipped parity, `inr y` exits with `y`. -/
def parityK (s : CVal Unit PollOp Par) (e : CEvent Unit PollOp) : CVal Unit PollOp Un ⊕ CVal Unit PollOp Par :=
  match (e.reply : PUnit ⊕ PUnit) with
  | .inl _ => .inr (flip s)
  | .inr y => .inl y

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.QuotientExample
