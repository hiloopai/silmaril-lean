module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.Src.Defs

/-! # Sum-valued pure calls nested in arguments and keys

`s : atom → unit + unit` and `test2 : unit + unit → unit + unit` are declared
pure with sum results; `send : unit + unit → unit` and `keep : atom → unit`
are requests. Over one input atom `x`:
- `sendNested`: `send(s(x)); ()`, a sum-valued pure call as a request argument;
- `sendBound`: `let q = s(x) in send(q); ()`;
- `caseNested`: `case test2(s(x)) of inl _ ⇒ keep(x); () | inr _ ⇒ ()`, a
  sum-valued pure call inside a pure test key.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumArgExample

open LocallyNameless (Tm)

abbrev boolTy : Ty Unit := .coprod .unit .unit

inductive AOp where
  | s
  | test2
  | send
  | keep
  deriving DecidableEq

instance : HasTy AOp (Ty Unit) where
  src
    | .s => .base ()
    | .test2 => boolTy
    | .send => boolTy
    | .keep => .base ()
  trg
    | .s => boolTy
    | .test2 => boolTy
    | _ => .unit

instance : HasEff AOp Bool where
  eff
    | .s => false
    | .test2 => false
    | _ => true

theorem s_trg : instrTrg (τ := Ty Unit) AOp.s = .coprod .unit .unit := rfl
theorem test2_trg : instrTrg (τ := Ty Unit) AOp.test2 = .coprod .unit .unit := rfl

abbrev oneAtom : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.base ())

abbrev keepT {n : Nat} (v : Tm Empty AOp n) : Tm Empty AOp n := .let₁ (.op .keep v) .unit
abbrev sendT {n : Nat} (v : Tm Empty AOp n) : Tm Empty AOp n := .let₁ (.op .send v) .unit

def sendNested : Tm Empty AOp 1 := sendT (.op .s (.bv 0))
def sendBound : Tm Empty AOp 1 := .let₁ (.op .s (.bv 0)) (sendT (.bv 0))
def caseNested : Tm Empty AOp 1 := .case (.op .test2 (.op .s (.bv 0))) (keepT (.bv 1)) .unit

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumArgExample
