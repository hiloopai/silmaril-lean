module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreGen.Defs

/-! # A pure generator fed a pair with a variable, under an ordered primitive

One atom sort `()` and one bound atom `x : ()`. The signature has:
- pure constants `zero one : unit → ()`;
- pure binary generators `mixA mixB : () × () → ()`;
- effectful primitives `lo hi : () → unit`, ordered `lo ≤ hi` but not
  `hi ≤ lo`.

An input `i` is the pair `(x, c())` (`xc c`) or `(c(), x)` (`cx c`).
`call l m i` is `l(m(i))`: the nested pure value `m(i)` is the operand of the
effectful primitive `l`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreGenExample

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open PreGen (GSig)

/-- Two constant labels. -/
inductive Lit where
  | zero | one
  deriving DecidableEq

/-- Two binary pure generators. -/
inductive Mix where
  | mixA | mixB
  deriving DecidableEq

/-- Pure generators: constants and binary generators. -/
inductive Gen where
  | lit (c : Lit)
  | mix (m : Mix)
  deriving DecidableEq

/-- Two primitive levels. -/
inductive Lv where
  | lo | hi
  deriving DecidableEq

/-- The order table: everything except `hi ≤ lo`. -/
def Lv.leb : Lv → Lv → Bool
  | .hi, .lo => false
  | _, _ => true

instance : Preorder Lv where
  le x y := Lv.leb x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide

/-- The atom sort. -/
abbrev N : Ty Unit := .base ()

/-- Argument types of the pure generators. -/
abbrev Gen.src : Gen → Ty Unit
  | .lit _ => .unit
  | .mix _ => .product N N

/-- Constants `unit → ()`, binary generators `() × () → ()`, primitives `() → unit`. -/
abbrev Sig := GSig Gen Gen.src (fun _ => ()) Unit (fun _ => Lv) (fun _ => N) (fun _ => Ty.unit)

/-- One bound atom `x`. -/
abbrev Δx : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc N

/-- Inputs of the binary generators: `(x, c())` or `(c(), x)`. -/
inductive Inp where
  | xc (c : Lit)
  | cx (c : Lit)
  deriving DecidableEq

/-- The constant `c()` as a symbolic value. -/
abbrev vLit (c : Lit) : Free Sig false Δx N :=
  .app (GSig.gen (.lit c) : Sig) rfl (prodTy_base ()) () (.here ()) .unit

/-- The input `i` as a symbolic value. -/
def vInp : Inp → Free Sig false Δx (.product N N)
  | .xc c => .pair (.var 0 () rfl) (vLit c)
  | .cx c => .pair (vLit c) (.var 0 () rfl)

/-- The nested pure value `m(i)`. -/
abbrev vApp (m : Mix) (i : Inp) : Free Sig false Δx N :=
  .app (GSig.gen (.mix m) : Sig) rfl (prodTy_base ()) () (.here ()) (vInp i)

/-- `l(m(i))`. -/
abbrev call (l : Lv) (m : Mix) (i : Inp) : Tm Empty Sig 1 :=
  .op (.prim () l) (vApp m i).term

abbrev dCall (l : Lv) (m : Mix) (i : Inp) : Derivation Sig Γ₀ Δx (call l m i) Ty.unit :=
  .op (f := (.prim () l : Sig)) (vApp m i).derivation

/-- `call l mixA (xc zero)` is `l(mixA(x, zero()))`. -/
theorem call_xc (l : Lv) (c : Lit) :
    call l .mixA (.xc c) =
      .op (.prim () l) (.op (.gen (.mix .mixA)) (.pair (.bv 0) (.op (.gen (.lit c)) .unit))) :=
  rfl

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreGenExample
