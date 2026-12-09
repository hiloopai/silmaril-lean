module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Defs

/-! # A declared-pure call with a sum inside a product result

`p : atom → atom × (unit + atom)` is declared pure and `k : atom → atom` is a
request. The result of `p` is neither product-generated nor a sum, so it is
dispatched by the shape of the whole value. Over one input atom `x`:
- `fwd`: `let (a, o) = p(x) in case o of inl _ ⇒ k(a) | inr b ⇒ k(b)`,
  destructuring the result and forwarding its nested payload;
- `fwdA`: the same with the nested payload changed to `a` in the `inr`
  branch;
- `retest`: `let (a, o) = p(x) in let _ = k(a) in let (a', o') = p(x) in
  case o' of inl _ ⇒ k(a') | inr b ⇒ k(b)`, querying `p(x)` again after a
  request;
- `retestSame`: the same, reading the first answer `(a, o)` instead.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapedExample

open LocallyNameless (Tm)

inductive SOp where
  | p
  | k
  deriving DecidableEq

abbrev PT : Ty Unit := .product (.base ()) (.coprod .unit (.base ()))

instance : HasTy SOp (Ty Unit) where
  src
    | _ => .base ()
  trg
    | .p => PT
    | .k => .base ()

instance : HasEff SOp Bool where
  eff
    | .p => false
    | .k => true

abbrev oneAtom : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.base ())

/-- Under `let₂`: `o` is `#0`, `a` is `#1`; in the `inl` branch `a` is `#2`,
in the `inr` branch `b` is `#0`. -/
def fwd : Tm Empty SOp 1 := .let₂ (.op .p (.bv 0)) (.case (.bv 0) (.op .k (.bv 2)) (.op .k (.bv 0)))
def fwdA : Tm Empty SOp 1 := .let₂ (.op .p (.bv 0)) (.case (.bv 0) (.op .k (.bv 2)) (.op .k (.bv 2)))

def retest : Tm Empty SOp 1 :=
  .let₂ (.op .p (.bv 0)) (.let₁ (.op .k (.bv 1))
    (.let₂ (.op .p (.bv 3)) (.case (.bv 0) (.op .k (.bv 2)) (.op .k (.bv 0)))))
def retestSame : Tm Empty SOp 1 :=
  .let₂ (.op .p (.bv 0)) (.let₁ (.op .k (.bv 1)) (.case (.bv 1) (.op .k (.bv 3)) (.op .k (.bv 0))))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapedExample
