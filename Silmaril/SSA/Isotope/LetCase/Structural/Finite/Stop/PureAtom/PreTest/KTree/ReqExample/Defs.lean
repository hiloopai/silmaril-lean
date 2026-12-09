module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.ShapeReply.Example.Defs

/-! # Generator keys before and after a generic request

One pure generator `g : () → ()`, requests `r : () → (() × ()) + unit` (key `true`)
and `s : () → ()` (key `false`), one input `a`. After `r`'s pair reply
`inl (y, z)` the slots are `y, z, a` (`Γp`).

- `tDup l m = case test(g(a)) of`
  `  inl _ => let x = r_l(a) in case x of inl (y, z) => case test(g(a)) of`
  `      inl _ => (case test(g(y)) of inl _ => S | inr _ => y) | inr _ => y`
  `    | inr _ => a`
  `| inr _ => a`, with `S = let w = s_m(z) in w`:
  the key `g(a)` is tested before the request and **again after the nested
  reply**, around a test of the **distinct** key `g(y)` on a reply atom;
- `tOne l m` drops the repeated test;
- `tSwap l m` tests `g(a)` instead of `g(y)` after the reply;
- `tTop l m = case test(g(a)) of _ => Q | _ => Q` with `Q = let x = r_l(a) in case x of
  inl (y, z) => S | inr _ => a`, against the **opaque** test-free leaf
  `leafQ l m = let c = a in Q[c/a]`, which makes the same requests behind a pure
  alias.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeReqExample

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open PreTest (KTree TSig)
open PreProd (PrSig)
open PreGenExample (Lv N)
open PreTestShapeReplyExample (R rtrg Δa Γp)

/-- `g : () → ()` pure; `r`, `s` as in `PreTestShapeReplyExample`. -/
abbrev Sig := TSig Unit (fun _ => N) (fun _ => .atom ()) Bool (fun _ => Lv) (fun _ => N) rtrg ()

abbrev KT {n : Nat} (Γ : BoundCtx (Ty Unit) n) : Type :=
  KTree Unit (fun _ => N) (fun _ => .atom ()) Bool (fun _ => Lv) (fun _ => N) rtrg () Γ N

/-- `g(v)`. -/
abbrev gOf {n : Nat} {Γ : BoundCtx (Ty Unit) n} (v : Free Sig false Γ N) : Free Sig false Γ N :=
  .app (PrSig.gen () : Sig) rfl (prodTy_base ()) () (.here ()) v

abbrev va : Free Sig false Δa N := .var 0 () rfl
/-- `g(a)`, before the request. -/
abbrev ga : Free Sig false Δa N := gOf va
/-- `g(a)` after the pair reply (`a` is slot `2`). -/
abbrev ga' : Free Sig false Γp N := gOf (.var 2 () rfl)
/-- `g(y)` for the reply atom `y`. -/
abbrev gy : Free Sig false Γp N := gOf (.var 0 () rfl)

/-- `let w = s_m(z) in w`, after the pair reply. -/
abbrev sZ (m : Lv) : KT Γp :=
  .leaf (.let₁ (.op (f := (TSig.eprim false m : Sig)) (Free.var (Φ := Sig) (pe := false) (Δ := Γp)
    1 () rfl).derivation) (varDerivation 0 rfl))
/-- `y`. -/
abbrev retY : KT Γp := .leaf (varDerivation 0 rfl)
/-- `a`. -/
abbrev retA : KT Δa := .leaf (varDerivation 0 rfl)

/-- The continuations of `r`: `pc` on the pair reply, `a` on unit. -/
def contK (pc : KT Γp) : (σ : Shape R) → KT (σ.extend Δa).2
  | .inl (.pair (.atom _) (.atom _)) => pc
  | .inr .unit => retA

abbrev reqR (l : Lv) (pc : KT Γp) : KT Δa := .req true l va (contK pc)

abbrev tDup (l m : Lv) : KT Δa :=
  .test ga (reqR l (.test ga' (.test gy (sZ m) retY) retY)) retA
abbrev tOne (l m : Lv) : KT Δa := .test ga (reqR l (.test gy (sZ m) retY)) retA
abbrev tSwap (l m : Lv) : KT Δa := .test ga (reqR l (.test ga' (sZ m) retY)) retA

/-- The request with a test-free pair continuation. -/
abbrev reqQ (l m : Lv) : KT Δa := reqR l (sZ m)

abbrev tTop (l m : Lv) : KT Δa := .test ga (reqQ l m) (reqQ l m)

/-- Read `a` through the alias `c`. -/
abbrev toAliasA : BoundCtx.Renaming Δa (Δa.snoc N) := ⟨fun _ => 0, fun i => by fin_cases i; rfl⟩

/-- `let c = a in t[c/a]`. -/
abbrev aliasA {t : Tm Empty Sig 1} (d : Derivation Sig Γ₀ Δa t N) :
    Derivation Sig Γ₀ Δa (.let₁ (.bv 0) (t.rename toAliasA.toFun)) N :=
  .let₁ (.bv (ι := 0)) (d.rename toAliasA)

/-- The opaque leaf making `reqQ`'s requests behind the alias. -/
abbrev leafQ (l m : Lv) : KT Δa := .leaf (aliasA (reqQ l m).termDer)

/-! ## Two exits of the same payload type, packed

The packed encodings of two-exit code with both exits of type `()` (in the
nested sum `() + (() + empty)`, exit order): `exitT l` returns the request
`s_l(a)` at exit `0` when `test(a)` holds and `a` at exit `1` otherwise;
`exitS l` swaps the two exits. -/

/-- The packed exit type of two `()` exits. -/
abbrev exitTy : Ty Unit := .coprod N (.coprod N .empty)

/-- `case test(a) of inl _ => inl s_l(a) | inr _ => inr (inl a)`. -/
abbrev exitT (l : Lv) : Tm Empty Sig 1 :=
  .case (.op TSig.test (.bv 0)) (.inl (.op (TSig.eprim false l : Sig) (.bv 1))) (.inr (.inl (.bv 1)))

/-- `case test(a) of inl _ => inr (inl s_l(a)) | inr _ => inl a`. -/
abbrev exitS (l : Lv) : Tm Empty Sig 1 :=
  .case (.op TSig.test (.bv 0)) (.inr (.inl (.op (TSig.eprim false l : Sig) (.bv 1)))) (.inl (.bv 1))

abbrev dExitT (l : Lv) : Derivation Sig Γ₀ Δa (exitT l) exitTy :=
  .case (A := .unit) (B := .unit) (.op (f := TSig.test) (.bv (ι := 0)))
    (.inl (.op (f := (TSig.eprim false l : Sig)) (.bv (ι := 1)))) (.inr (.inl (.bv (ι := 1))))

abbrev dExitS (l : Lv) : Derivation Sig Γ₀ Δa (exitS l) exitTy :=
  .case (A := .unit) (B := .unit) (.op (f := TSig.test) (.bv (ι := 0)))
    (.inr (.inl (.op (f := (TSig.eprim false l : Sig)) (.bv (ι := 1))))) (.inl (.bv (ι := 1)))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeReqExample
