module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.ShapeReply.Example.Defs

/-! # Re-testing a slot after a nested reply

The signature of `PreTestShapeReplyExample`: requests `r : () → (() × ()) + unit`
and `s : () → ()`, one input `a`. In

  `tree c₁ e₁ e₂ c₂ = case test(a) of`
  `  inl _ => let x = r(a) in case x of inl (y, z) => case test(a) of inl _ => c₁ | inr _ => e₁`
  `                                   | inr _ => a`
  `  inr _ => let x = r(a) in case x of inl (y, z) => case test(a) of inl _ => e₂ | inr _ => c₂`
  `                                   | inr _ => a`

the slot `a` is tested **before** the request and **re-tested after** its nested
reply, in the pair continuation (where `a` is the weakened slot `2`). The
branches `c₁` (both answers `inl`) and `c₂` (both `inr`) are reachable; `e₁`
and `e₂` contradict the first test.

- `base`: `c₁ = (let w = s(z) in w)`, `c₂ = e₁ = e₂ = y`;
- `contra`: `e₁` changed to `let w = s(z) in w`, an effect change on a
  contradictory branch;
- `reach`: `c₂` changed to `let w = s(z) in w`, the same effect change on a
  reachable branch.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestBTreeExample

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open PreTest (BTree TSig)
open PreGenExample (Lv N)
open PreTestShapeReplyExample (R rtrg Sig Δa Γp va vz)

abbrev BT {n : Nat} (Γ : BoundCtx (Ty Unit) n) : Type :=
  BTree Empty (fun e => e.elim) (fun e => e.elim) Bool (fun _ => Lv) (fun _ => N) rtrg () Γ N

/-- The leaf returning slot `i`. -/
abbrev ret {n : Nat} {Γ : BoundCtx (Ty Unit) n} (i : Fin n) (hi : Γ.get i = N) : BT Γ :=
  .leaf (varDerivation i hi)

/-- The atom-reply continuation of `s`: return the reply. -/
def retW {n : Nat} {Γ : BoundCtx (Ty Unit) n} : (σ : Shape N) → BT (σ.extend Γ).2
  | .atom _ => (ret (Γ := Γ.snoc N) 0 rfl : BT (Γ.snoc N))

/-- `let w = s_m(z) in w`, over the pair slots. -/
abbrev sz (m : Lv) : BT Γp := .req false m vz retW

/-- `y`, over the pair slots. -/
abbrev yy : BT Γp := ret 0 rfl

/-- The continuations of `r`: the pair shape re-tests `a` (slot `2`). -/
def cont (pl pr : BT Γp) : (σ : Shape R) → BT (σ.extend Δa).2
  | .inl (.pair (.atom _) (.atom _)) => (.test (Γ := Γp) 2 rfl pl pr : BT Γp)
  | .inr .unit => (ret (Γ := Δa) 0 rfl : BT Δa)

/-- The request `r_l(a)` with a re-test of `a` in its pair continuation. -/
abbrev reqR (l : Lv) (pl pr : BT Γp) : BT Δa := .req true l va (cont pl pr)

/-- Test `a`, request `r`, re-test `a` after the nested reply. -/
abbrev tree (l : Lv) (c₁ e₁ e₂ c₂ : BT Γp) : BT Δa :=
  .test 0 rfl (reqR l c₁ e₁) (reqR l e₂ c₂)

abbrev base (l m : Lv) : BT Δa := tree l (sz m) yy yy yy
abbrev contra (l m : Lv) : BT Δa := tree l (sz m) (sz m) yy yy
abbrev reach (l m : Lv) : BT Δa := tree l (sz m) yy yy (sz m)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestBTreeExample
