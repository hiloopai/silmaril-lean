module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Defs

/-! # A declared-pure call whose result contains an avoidable `empty`

`g : atom → (atom × empty) + atom` is declared pure and `k : atom → atom` is
a request. The result of `g` is not sum-generated (it contains `empty`), but
it is inhabited: its only shapes are `inr` of an atom. Over one input `x`:
- `deadK`: `case g(x) of inl _ ⇒ k(x) | inr a ⇒ k(a)`;
- `deadAbort`: `case g(x) of inl p ⇒ let (_, e) = p in abort e | inr a ⇒ k(a)`;
- `liveX`: `case g(x) of inl _ ⇒ k(x) | inr _ ⇒ k(x)`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.InhabitedExample

open LocallyNameless (Tm)

inductive IOp where
  | g
  | k
  deriving DecidableEq

abbrev GT : Ty Unit := .coprod (.product (.base ()) .empty) (.base ())

instance : HasTy IOp (Ty Unit) where
  src
    | _ => .base ()
  trg
    | .g => GT
    | .k => .base ()

instance : HasEff IOp Bool where
  eff
    | .g => false
    | .k => true

abbrev oneAtom : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.base ())

def deadK : Tm Empty IOp 1 := .case (.op .g (.bv 0)) (.op .k (.bv 1)) (.op .k (.bv 0))
def deadAbort : Tm Empty IOp 1 := .case (.op .g (.bv 0)) (.let₂ (.bv 0) (.abort (.bv 0))) (.op .k (.bv 0))
def liveX : Tm Empty IOp 1 := .case (.op .g (.bv 0)) (.op .k (.bv 1)) (.op .k (.bv 1))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.InhabitedExample
