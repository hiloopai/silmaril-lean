module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.HTree.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.ShapeReply.Example.Defs

/-! # An asymmetric nested-reply example for `HTree`

The signature, body and derivations of `PreTestShapeReplyExample`: requests
`r : () → (() × ()) + unit` and `s : () → ()`, one input `a`, and

  `top l m = let x = r_l(a) in case x of inl p => (let (y, z) = p in M) | inr _ => a`,
  `M = case test(y) of inl _ => (let w = s_m(z) in w) | inr _ => y`,

now as an `HTree` whose requests are all generic (`s` has the atom reply
shape only).

- `testTop l m = case test(a) of inl _ => top l m | inr _ => top l m`: a
  **redundant** slot test before the nested-reply request, on one side only;
- `topU l m`: the unit branch requests `s_m(a)` before returning;
- `testTopU l m = case test(a) of inl _ => top l m | inr _ => topU l m`: the test
  now selects a changed unit branch on its `inr` side.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestHTreeExample

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open PreTest (HTree TSig)
open PreGenExample (Lv N)
open PreTestShapeReplyExample

abbrev HT {n : Nat} (Γ : BoundCtx (Ty Unit) n) : Type :=
  HTree Empty (fun e => e.elim) (fun e => e.elim) Bool (fun _ => Lv) (fun _ => N) rtrg () Γ N

/-- The leaf returning the newest slot. -/
abbrev leaf0 {n : Nat} {Γ : BoundCtx (Ty Unit) n} : HT (Γ.snoc N) := .leaf (varDerivation 0 rfl)

/-- The atom-reply continuation of `s`: return the reply. -/
def retW {n : Nat} {Γ : BoundCtx (Ty Unit) n} : (σ : Shape N) → HT (σ.extend Γ).2
  | .atom _ => leaf0

/-- `let w = s_m(v) in w`, as a generic request. -/
abbrev reqS {n : Nat} {Γ : BoundCtx (Ty Unit) n} (m : Lv) (v : Free Sig false Γ N) : HT Γ :=
  .req false m v (body := .bv 0) (.bv (ι := 0)) retW

/-- `case test(y) of inl _ => (let w = s_m(z) in w) | inr _ => y`. -/
abbrev pairH (m : Lv) : HT Γp := .test 0 rfl (reqS m vz) leaf0

/-- The per-shape continuations of `r`. -/
def nextH (m : Lv) (u : HT Δa) : (σ : Shape R) → HT (σ.extend Δa).2
  | .inl (.pair (.atom _) (.atom _)) => pairH m
  | .inr .unit => u

abbrev topH (l m : Lv) : HT Δa := .req true l va (dBody m dA) (nextH m leaf0)

abbrev topUH (l m : Lv) : HT Δa := .req true l va (dBody m (dS m)) (nextH m (reqS m va))

/-- A redundant test of `a` before the request. -/
abbrev testTop (l m : Lv) : HT Δa := .test 0 rfl (topH l m) (topH l m)

/-- A test of `a` selecting a changed unit branch on its `inr` side. -/
abbrev testTopU (l m : Lv) : HT Δa := .test 0 rfl (topH l m) (topUH l m)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestHTreeExample
