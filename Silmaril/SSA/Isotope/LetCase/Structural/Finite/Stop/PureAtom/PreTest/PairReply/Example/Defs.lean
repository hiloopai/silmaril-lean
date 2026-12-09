module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Skel.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreGen.Example.Defs

/-! # Requests with a pair reply

The pure test `test : () → unit + unit` and requests `r lo ≤ r hi : () → () × ()`
whose reply is a **pair of atoms**; one input atom `a`.

- `pick l` is the tree `let (y, z) = r_l(a) in case test(y) of inl _ => z | inr _ => y`:
  it tests the first reply component and returns the second, or the first;
- `swapped l` is the same tree with the leaves exchanged:
  `… case test(y) of inl _ => y | inr _ => z`;
- `second l` is the tree `let (y, z) = r_l(a) in z`;
- `viaP l` is the test-free term `let p = r_l(a) in let (u, w) = p in w`: the pair
  reply is bound whole and destructured later, inside one opaque leaf;
- `viaPFst l` is `let p = r_l(a) in let (u, w) = p in u`: the other component.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestPairReplyExample

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open PreTest (Skel TSig)
open PreGenExample (Lv N)

/-- `test : () → unit + unit`, requests `() → () × ()`. -/
abbrev Sig := TSig Empty (fun e => e.elim) (fun e => e.elim) Unit (fun _ => Lv) (fun _ => N)
  (fun _ => .product N N) ()

abbrev r (l : Lv) : Sig := TSig.eprim () l

/-- Skeletons with an atom result. -/
abbrev SK {n : Nat} (Γ : BoundCtx (Ty Unit) n) : Type :=
  Skel Empty (fun e => e.elim) (fun e => e.elim) Unit (fun _ => Lv) (fun _ => N)
    (fun _ => .product N N) () Γ N

/-- The input `a`. -/
abbrev Δa : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc N

/-- `a, y, z`: `y` is `bv 1`, `z` is `bv 0`. -/
abbrev Δyz : BoundCtx (Ty Unit) 3 := (Δa.snoc N).snoc N

/-- The symbolic operand `a`. -/
abbrev va : Free Sig false Δa N := .var 0 () rfl

/-- The leaf returning slot `i`. -/
def slot (i : Fin 3) : SK Δyz :=
  .leaf (varDerivation i (by fin_cases i <;> rfl)) (varDerivation i (by fin_cases i <;> rfl))
    trivial trivial

/-- `case test(y) of inl _ => i | inr _ => j`. -/
abbrev testY (i j : Fin 3) : SK Δyz := .test 1 rfl (slot i) (slot j)

/-- `let (y, z) = r_l(a) in case test(y) of inl _ => z | inr _ => y`. -/
abbrev pick (l : Lv) : SK Δa := .req2 () l l va () () rfl (testY 0 1)

/-- `let (y, z) = r_l(a) in case test(y) of inl _ => y | inr _ => z`. -/
abbrev swapped (l : Lv) : SK Δa := .req2 () l l va () () rfl (testY 1 0)

/-- `let (y, z) = r_l(a) in z`. -/
abbrev second (l : Lv) : SK Δa := .req2 () l l va () () rfl (slot 0)

/-- `let p = r_l(a) in let (u, w) = p in w`. -/
abbrev viaP (l : Lv) : Tm Empty Sig 1 := .let₁ (.op (r l) va.term) (.let₂ (.bv 0) (.bv 0))

abbrev dViaP (l : Lv) : Derivation Sig Γ₀ Δa (viaP l) N :=
  .let₁ (.op (f := r l) va.derivation) (.let₂ (.bv (ι := 0)) (.bv (ι := 0)))

/-- `let p = r_l(a) in let (u, w) = p in u`. -/
abbrev viaPFst (l : Lv) : Tm Empty Sig 1 := .let₁ (.op (r l) va.term) (.let₂ (.bv 0) (.bv 1))

abbrev dViaPFst (l : Lv) : Derivation Sig Γ₀ Δa (viaPFst l) N :=
  .let₁ (.op (f := r l) va.derivation) (.let₂ (.bv (ι := 0)) (.bv (ι := 1)))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestPairReplyExample
