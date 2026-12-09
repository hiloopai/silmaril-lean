module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Skel.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreGen.Example.Defs

/-! # Requests with a sum reply

The pure test `test : () → unit + unit`, requests `r lo ≤ r hi : () → () + ()`
whose reply is a **sum of atoms**, and requests `s lo ≤ s hi : () → ()`; one
input atom `a`.

- `sched l m` is the tree `case r_l(a) of inl y => (let w = s_m(y) in w) | inr z => z`:
  the request `r` runs once; its tag selects the branch, and the left tag
  triggers an additional visible request `s` on the payload while the right
  tag returns the payload;
- `swapped l m` exchanges the branches: `… inl y => y | inr z => (let w = s_m(z) in w)`;
- `both l m` changes the scheduling: both tags trigger `s`;
- `viaX l m` is the test-free term
  `let x = r_l(a) in case x of inl y => (let w = s_m(y) in w) | inr z => z`: the sum
  reply is bound whole and cased later, inside one opaque leaf;
- `viaXSwap l m` is the same leaf with the branches exchanged.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestSumReplyExample

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open PreTest (Skel TSig)
open PreGenExample (Lv N)

/-- The reply types: `r` (key `true`) replies `() + ()`, `s` (key `false`)
replies `()`. -/
abbrev rtrg (k : Bool) : Ty Unit := bif k then .coprod N N else N

/-- `test : () → unit + unit`, requests `r : () → () + ()` and `s : () → ()`. -/
abbrev Sig := TSig Empty (fun e => e.elim) (fun e => e.elim) Bool (fun _ => Lv) (fun _ => N) rtrg ()

abbrev r (l : Lv) : Sig := TSig.eprim true l
abbrev s (m : Lv) : Sig := TSig.eprim false m

/-- Skeletons with an atom result. -/
abbrev SK {n : Nat} (Γ : BoundCtx (Ty Unit) n) : Type :=
  Skel Empty (fun e => e.elim) (fun e => e.elim) Bool (fun _ => Lv) (fun _ => N) rtrg () Γ N

/-- The input `a`. -/
abbrev Δa : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc N

/-- `a` and a payload `y` (`bv 0`). -/
abbrev Δy : BoundCtx (Ty Unit) 2 := Δa.snoc N

/-- The symbolic operand `a`. -/
abbrev va : Free Sig false Δa N := .var 0 () rfl

/-- The symbolic operand `y`, the payload. -/
abbrev vy : Free Sig false Δy N := .var 0 () rfl

/-- The leaf returning the newest slot. -/
def ret0 {n : Nat} {Γ : BoundCtx (Ty Unit) n} : SK (Γ.snoc N) :=
  .leaf (varDerivation 0 rfl) (varDerivation 0 rfl) trivial trivial

/-- `let w = s_m(y) in w`. -/
abbrev more (m : Lv) : SK Δy := .req false m m vy () rfl ret0

/-- `case r_l(a) of inl y => (let w = s_m(y) in w) | inr z => z`. -/
abbrev sched (l m : Lv) : SK Δa := .reqS true l l va () () rfl (more m) ret0

/-- `case r_l(a) of inl y => y | inr z => (let w = s_m(z) in w)`. -/
abbrev swapped (l m : Lv) : SK Δa := .reqS true l l va () () rfl ret0 (more m)

/-- `case r_l(a) of inl y => (let w = s_m(y) in w) | inr z => (let w = s_m(z) in w)`. -/
abbrev both (l m : Lv) : SK Δa := .reqS true l l va () () rfl (more m) (more m)

/-- The payload operand inside the opaque leaf. -/
abbrev vx : Free Sig false ((Δa.snoc (.coprod N N)).snoc N) N := .var 0 () rfl

/-- `let w = s_m(y) in w`, inside the opaque leaf. -/
abbrev moreX (m : Lv) : Tm Empty Sig 3 := .let₁ (.op (s m) vx.term) (.bv 0)

abbrev dMoreX (m : Lv) : Derivation Sig Γ₀ ((Δa.snoc (.coprod N N)).snoc N) (moreX m) N :=
  .let₁ (.op (f := s m) vx.derivation) (.bv (ι := 0))

/-- `let x = r_l(a) in case x of inl y => (let w = s_m(y) in w) | inr z => z`. -/
abbrev viaX (l m : Lv) : Tm Empty Sig 1 := .let₁ (.op (r l) va.term) (.case (.bv 0) (moreX m) (.bv 0))

abbrev dViaX (l m : Lv) : Derivation Sig Γ₀ Δa (viaX l m) N :=
  .let₁ (.op (f := r l) va.derivation)
    (.case (A := N) (B := N) (.bv (ι := 0)) (dMoreX m) (.bv (ι := 0)))

/-- `let x = r_l(a) in case x of inl y => y | inr z => (let w = s_m(z) in w)`. -/
abbrev viaXSwap (l m : Lv) : Tm Empty Sig 1 :=
  .let₁ (.op (r l) va.term) (.case (.bv 0) (.bv 0) (moreX m))

abbrev dViaXSwap (l m : Lv) : Derivation Sig Γ₀ Δa (viaXSwap l m) N :=
  .let₁ (.op (f := r l) va.derivation)
    (.case (A := N) (B := N) (.bv (ι := 0)) (.bv (ι := 0)) (dMoreX m))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestSumReplyExample
