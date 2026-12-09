module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Defs

/-! # Requests in argument positions

`k1, k2 : atom → atom` are requests and `s : atom → unit + unit` is declared
pure. Over one input atom `x`:
- `nest12`: `k1(k2(x))`, which requests `k2` first;
- `nest21`: `k2(k1(x))`, the opposite order;
- `bind12`: `let y = k2(x) in k1(y)`, the explicit left-to-right bind;
- `caseEff`: `case s(k1(x)) of inl _ ⇒ k2(x) | inr _ ⇒ x`, an effectful
  scrutinee.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.EffectExample

open LocallyNameless (Tm)

inductive EOp where
  | k1
  | k2
  | s
  deriving DecidableEq

instance : HasTy EOp (Ty Unit) where
  src
    | _ => .base ()
  trg
    | .s => .coprod .unit .unit
    | _ => .base ()

instance : HasEff EOp Bool where
  eff
    | .s => false
    | _ => true

abbrev oneAtom : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.base ())

def nest12 : Tm Empty EOp 1 := .op .k1 (.op .k2 (.bv 0))
def nest21 : Tm Empty EOp 1 := .op .k2 (.op .k1 (.bv 0))
def bind12 : Tm Empty EOp 1 := .let₁ (.op .k2 (.bv 0)) (.op .k1 (.bv 0))
def bind21 : Tm Empty EOp 1 := .let₁ (.op .k1 (.bv 0)) (.op .k2 (.bv 0))
def caseEff : Tm Empty EOp 1 := .case (.op .s (.op .k1 (.bv 0))) (.op .k2 (.bv 1)) (.bv 1)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.EffectExample
