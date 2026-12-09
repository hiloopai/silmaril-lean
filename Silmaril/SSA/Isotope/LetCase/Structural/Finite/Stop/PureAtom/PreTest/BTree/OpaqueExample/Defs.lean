module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.Example.Defs

/-! # A generic request tree against an opaque leaf

The signature of `PreTestShapeReplyExample`: requests `r : () → (() × ()) + unit`
and `s : () → ()`, one input `a`.

- `tT l m` is the generic `BTree`
  `case test(a) of _ => let x = r_l(a) in case x of inl (y, z) => (case test(a) of _ => let w = s_m(z) in w)
  | inr _ => a` (both test branches equal): a test of `a` before the request and a
  re-test of the **same** `a` after the nested reply;
- `leafOf T` is the **opaque** test-free leaf `let c = a in T[c/a]`: the request
  of the test-free tree `T` hidden behind the pure alias `c`;
- `plain l m` is the test-free tree `let x = r_l(a) in case x of inl (y, z) => let w = s_m(z) in w
  | inr _ => a`; `plainY` requests `s` on `y` instead of `z` (a changed operand);
  `plainU` makes a request `s_m(a)` in the unit branch (a different reachable
  branch).
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestBTreeOpaqueExample

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open PreTest (BTree TSig)
open PreGenExample (Lv N)
open PreTestShapeReplyExample (R rtrg Sig Δa Γp va vz)
open PreTestBTreeExample (BT ret retW sz tree)

/-- The test-free continuations of `r`: `pc` on the pair shape, `uc` on unit. -/
def contP (pc : BT Γp) (uc : BT Δa) : (σ : Shape R) → BT (σ.extend Δa).2
  | .inl (.pair (.atom _) (.atom _)) => pc
  | .inr .unit => uc

/-- The operand `y`. -/
abbrev vy : Free Sig false Γp N := .var 0 () rfl

/-- `let w = s_m(y) in w`. -/
abbrev sy (m : Lv) : BT Γp := .req false m vy retW

/-- `let w = s_m(a) in w`, over `a`. -/
abbrev sa (m : Lv) : BT Δa := .req false m va retW

abbrev plain (l m : Lv) : BT Δa := .req true l va (contP (sz m) (ret 0 rfl))
abbrev plainY (l m : Lv) : BT Δa := .req true l va (contP (sy m) (ret 0 rfl))
abbrev plainU (l m : Lv) : BT Δa := .req true l va (contP (sz m) (sa m))

/-- The tree with a test of `a` before the request and a re-test after it. -/
abbrev tT (l m : Lv) : BT Δa := tree l (sz m) (sz m) (sz m) (sz m)

/-- Read `a` through the alias `c`. -/
abbrev toAlias : BoundCtx.Renaming Δa (Δa.snoc N) := ⟨fun _ => 0, fun i => by fin_cases i; rfl⟩

/-- `let c = a in t[c/a]`. -/
abbrev aliasDer {t : Tm Empty Sig 1} (d : Derivation Sig Γ₀ Δa t N) :
    Derivation Sig Γ₀ Δa (.let₁ (.bv 0) (t.rename toAlias.toFun)) N :=
  .let₁ (.bv (ι := 0)) (d.rename toAlias)

/-- The opaque leaf hiding the requests of `T` behind the alias. -/
abbrev leafOf (T : BT Δa) : BT Δa := .leaf (aliasDer T.termDer)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestBTreeOpaqueExample
