module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.Src.Defs

/-! # Destructuring a product-valued pure call

`pp : atom → atom × atom` and `test : atom → unit + unit` are declared
pure; `keep : atom → unit` is a request. Over one input atom `x`:
- `destr`: `let (a, b) = pp(x) in case test(a) of inl _ ⇒ keep(b); () | inr _ ⇒ ()`;
- `swapped`: the same keeping `a`;
- `explicitB`, `explicitA`: the same with the projections written out,
  `case test(let (a, b) = pp(x) in a) of inl _ ⇒ keep(let (a, b) = pp(x) in b); () | …`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PureLet2Example

open LocallyNameless (Tm)

inductive LOp where
  | pp
  | test
  | keep
  deriving DecidableEq

instance : HasTy LOp (Ty Unit) where
  src
    | _ => .base ()
  trg
    | .pp => .product (.base ()) (.base ())
    | .test => .coprod .unit .unit
    | .keep => .unit

instance : HasEff LOp Bool where
  eff
    | .keep => true
    | _ => false

theorem pp_trg : instrTrg (τ := Ty Unit) LOp.pp = .product (.base ()) (.base ()) := rfl
theorem test_trg : instrTrg (τ := Ty Unit) LOp.test = .coprod .unit .unit := rfl

abbrev oneAtom : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.base ())

/-- `keep(v); ()`. -/
abbrev keepT {n : Nat} (v : Tm Empty LOp n) : Tm Empty LOp n := .let₁ (.op .keep v) .unit

def destr : Tm Empty LOp 1 :=
  .let₂ (.op .pp (.bv 0)) (.case (.op .test (.bv 1)) (keepT (.bv 1)) .unit)
def swapped : Tm Empty LOp 1 :=
  .let₂ (.op .pp (.bv 0)) (.case (.op .test (.bv 1)) (keepT (.bv 2)) .unit)

def explicitB : Tm Empty LOp 1 :=
  .case (.op .test (.let₂ (.op .pp (.bv 0)) (.bv 1))) (keepT (.let₂ (.op .pp (.bv 1)) (.bv 0))) .unit
def explicitA : Tm Empty LOp 1 :=
  .case (.op .test (.let₂ (.op .pp (.bv 0)) (.bv 1))) (keepT (.let₂ (.op .pp (.bv 1)) (.bv 1))) .unit

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PureLet2Example
