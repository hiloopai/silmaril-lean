module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.Ctx.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.OpaqueExample.Defs

/-! # A composite input: `a : ()`, `x : (() × ()) + unit`

The signature of `PreTestShapeReplyExample` (requests `r`, `s : () → ()`), over
the **non-atomic** input context `Γx = a : (), x : (() × ()) + unit`. Its input
shapes are the pair shape `inl (y, z)` (flattened atom slots `a, z, y`) and the
unit shape `inr ()` (slot `a`).

- `body m eA` (from `PreTestShapeReplyExample`) is the hand-written term
  `case x of inl p => (let (y, z) = p in`
  `  case test(y) of inl _ => (let w = s_m(z) in w) | inr _ => y) | inr _ => a`: it tests the **component** `y` after unpacking the pair case;
- `uIn m` is `let c = x in B[c/x]`, a pure alias of the composite input in front
  of the term `B` built (`BTree.built`) from the trees `pcR m` (pair shape: test
  `y`, then **re-test** `y`; the contradictory branch returns `z`) and `a`
  (unit shape);
- `uY m`: the pair tree requests `s` on `y` instead of `z` (a changed
  component);
- `uU m`: the unit tree makes a request `s_m(a)` (a changed reachable request).
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestBTreeCtxExample

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open PreTest (BTree TSig)
open PreGenExample (Lv N)
open PreTestShapeReplyExample (R rtrg Sig Δa Γp)
open PreTestBTreeExample (BT ret sz yy)
open PreTestBTreeOpaqueExample (contP sy sa)

/-- The input context `a : (), x : (() × ()) + unit`. -/
abbrev Γx : BoundCtx (Ty Unit) 2 := Δa.snoc R

/-- `z`, over the pair slots. -/
abbrev zz : BT Γp := ret 1 rfl

/-- `case test(y) of inl _ => (let w = s_m(z) in w) | inr _ => y`. -/
abbrev pc (m : Lv) : BT Γp := .test 0 rfl (sz m) yy

/-- `case test(y) of inl _ => (case test(y) of inl _ => (let w = s_m(z) in w) | inr _ => z)
| inr _ => y`. -/
abbrev pcR (m : Lv) : BT Γp := .test 0 rfl (.test 0 rfl (sz m) zz) yy

/-- `case test(y) of inl _ => (let w = s_m(y) in w) | inr _ => y`. -/
abbrev pcY (m : Lv) : BT Γp := .test 0 rfl (sy m) yy

/-- Read `x` through the alias `c` (`a` is slot `2` of `a, x, c`). -/
abbrev toAliasX : BoundCtx.Renaming Γx (Γx.snoc R) :=
  ⟨Fin.cases 0 (fun j => j.succ.succ), fun i => by fin_cases i <;> rfl⟩

/-- `let c = x in t[c/x]`. -/
abbrev aliasTm (t : Tm Empty Sig 2) : Tm Empty Sig 2 := .let₁ (.bv 0) (t.rename toAliasX.toFun)

abbrev aliasX {t : Tm Empty Sig 2} (d : Derivation Sig Γ₀ Γx t N) :
    Derivation Sig Γ₀ Γx (aliasTm t) N :=
  .let₁ (.bv (ι := 0)) (d.rename toAliasX)

/-- The alias in front of the term built from a pair tree and a unit tree. -/
abbrev aliasOf (pt : BT Γp) (ut : BT Δa) : Tm Empty Sig 2 := aliasTm (BTree.built (contP pt ut))

abbrev aliasDerOf (pt : BT Γp) (ut : BT Δa) : Derivation Sig Γ₀ Γx (aliasOf pt ut) N :=
  aliasX (BTree.builtDer (contP pt ut))

abbrev uIn (m : Lv) : Tm Empty Sig 2 := aliasOf (pcR m) (ret 0 rfl)
abbrev uY (m : Lv) : Tm Empty Sig 2 := aliasOf (pcY m) (ret 0 rfl)
abbrev uU (m : Lv) : Tm Empty Sig 2 := aliasOf (pcR m) (sa m)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestBTreeCtxExample
