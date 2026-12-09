module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Skel.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreGen.Example.Defs

/-! # Requests on product operands

The pure test `test : () → unit + unit` and requests `r lo ≤ r hi : () × () → ()`
whose operand is a **pair**; two input atoms `a, b` (`a` is `bv 1`).

- `post l` is the tree `case test(a) of inl _ => (let y = r_l((a, b)) in y) |
  inr _ => (let y = r_l((a, b)) in y)`: the explicit request's operand is the
  symbolic value `(a, b)`;
- `buried l` is the test-free leaf
  `let p = (a, b) in let (u, w) = p in let y = r_l((u, w)) in y`: the same request
  behind pair aliases;
- `swapped l` is `let y = r_l((b, a)) in y`: the operand components swapped.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestSymOpExample

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open PreTest (Skel TSig)
open PreGenExample (Lv N)

/-- `test : () → unit + unit`, requests `() × () → ()`. -/
abbrev Sig := TSig Empty (fun e => e.elim) (fun e => e.elim) Unit (fun _ => Lv)
  (fun _ => .product N N) (fun _ => N) ()

abbrev r (l : Lv) : Sig := TSig.eprim () l

/-- Skeletons with an atom result. -/
abbrev SK {n : Nat} (Γ : BoundCtx (Ty Unit) n) : Type :=
  Skel Empty (fun e => e.elim) (fun e => e.elim) Unit (fun _ => Lv) (fun _ => .product N N)
    (fun _ => N) () Γ N

/-- `a, b`. -/
abbrev Δab : BoundCtx (Ty Unit) 2 := (BoundCtx.nil.snoc N).snoc N

/-- The symbolic operand `(a, b)`. -/
abbrev vab : Free Sig false Δab (.product N N) := .pair (.var 1 () rfl) (.var 0 () rfl)

/-- The symbolic operand `(b, a)`. -/
abbrev vba : Free Sig false Δab (.product N N) := .pair (.var 0 () rfl) (.var 1 () rfl)

/-- The leaf returning the reply. -/
def lfy : SK (Δab.snoc N) := .leaf (varDerivation 0 rfl) (varDerivation 0 rfl) trivial trivial

/-- `let y = r_l((a, b)) in y`. -/
def reqP (l : Lv) : SK Δab := .req () l l vab () rfl lfy

/-- The explicit request after a test of `a`. -/
abbrev post (l : Lv) : SK Δab := .test 1 rfl (reqP l) (reqP l)

/-- `let p = (a, b) in let (u, w) = p in let y = r_l((u, w)) in y`. -/
abbrev buried (l : Lv) : Tm Empty Sig 2 :=
  .let₁ (.pair (.bv 1) (.bv 0)) (.let₂ (.bv 0) (.let₁ (.op (r l) (.pair (.bv 1) (.bv 0))) (.bv 0)))

abbrev dBuried (l : Lv) : Derivation Sig Γ₀ Δab (buried l) N :=
  .let₁ (.pair (.bv (ι := 1)) (.bv (ι := 0)))
    (.let₂ (.bv (ι := 0)) (.let₁ (.op (f := r l) (.pair (.bv (ι := 1)) (.bv (ι := 0)))) (.bv (ι := 0))))

/-- `let y = r_l((a, b)) in y`, directly. -/
abbrev direct (l : Lv) : Tm Empty Sig 2 := .let₁ (.op (r l) vab.term) (.bv 0)

abbrev dDirect (l : Lv) : Derivation Sig Γ₀ Δab (direct l) N :=
  .let₁ (.op (f := r l) vab.derivation) (.bv (ι := 0))

/-- `let y = r_l((b, a)) in y`. -/
abbrev swapped (l : Lv) : Tm Empty Sig 2 := .let₁ (.op (r l) vba.term) (.bv 0)

abbrev dSwapped (l : Lv) : Derivation Sig Γ₀ Δab (swapped l) N :=
  .let₁ (.op (f := r l) vba.derivation) (.bv (ι := 0))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestSymOpExample
