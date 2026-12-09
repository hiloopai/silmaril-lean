module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreGen.Example.Defs

/-! # Tests on a pure generator's result

One pure generator `g : () → ()` (an atom-valued operation, `PrSig.gen ()`),
requests `s_l : () → ()` (labels `Lv`), inputs `a, b` (`a` is slot `1`).

Keys: `ga = g(a)`, `gb = g(b)`, `gga = g(g(a))`, and the slot `a` itself.

- `rep l = case test(g(a)) of inl _ => (case test(g(a)) of inl _ => S | inr _ => b) | inr _ => a`
  repeats the key `g(a)`, where `S = let w = s_l(a) in w`;
  `one l = case test(g(a)) of inl _ => S | inr _ => a`;
- `bound l = let y = g(a) in case test(y) of inl _ => S | inr _ => a` binds the
  generator's result and tests it;
- `keyed e l = case test(e) of inl _ => S | inr _ => a` for a key `e`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeExample

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open PreTest (KTree TSig)
open PreProd (PrSig)
open PreGenExample (Lv N)

/-- `g : () → ()` pure; `s_l : () → ()`. -/
abbrev Sig := TSig Unit (fun _ => N) (fun _ => .atom ()) Bool (fun _ => Lv) (fun _ => N)
  (fun _ => N) ()

abbrev KT {n : Nat} (Γ : BoundCtx (Ty Unit) n) : Type :=
  KTree Unit (fun _ => N) (fun _ => .atom ()) Bool (fun _ => Lv) (fun _ => N) (fun _ => N) () Γ N

/-- The inputs `a, b`: `a` is `bv 1`, `b` is `bv 0`. -/
abbrev Δab : BoundCtx (Ty Unit) 2 := (BoundCtx.nil.snoc N).snoc N

/-- `g(v)`. -/
abbrev gOf {n : Nat} {Γ : BoundCtx (Ty Unit) n} (v : Free Sig false Γ N) : Free Sig false Γ N :=
  .app (PrSig.gen () : Sig) rfl (prodTy_base ()) () (.here ()) v

abbrev va : Free Sig false Δab N := .var 1 () rfl
abbrev vb : Free Sig false Δab N := .var 0 () rfl
abbrev ga : Free Sig false Δab N := gOf va
abbrev gb : Free Sig false Δab N := gOf vb
abbrev gga : Free Sig false Δab N := gOf ga

/-- The leaf `let w = s_l(a) in w`. -/
abbrev sA (l : Lv) : KT Δab :=
  .leaf (.let₁ (.op (f := (TSig.eprim false l : Sig)) va.derivation) (varDerivation 0 rfl))
/-- The leaf `a`. -/
abbrev retA : KT Δab := .leaf (varDerivation 1 rfl)
/-- The leaf `b`. -/
abbrev retB : KT Δab := .leaf (varDerivation 0 rfl)

abbrev keyed (e : Free Sig false Δab N) (l : Lv) : KT Δab := .test e (sA l) retA
abbrev one (l : Lv) : KT Δab := keyed ga l
abbrev rep (l : Lv) : KT Δab := .test ga (.test ga (sA l) retB) retA

/-- `let y = g(a) in case test(y) of inl _ => (let w = s_l(a) in w) | inr _ => a`. -/
abbrev bound (l : Lv) : Tm Empty Sig 2 :=
  .let₁ (.op (PrSig.gen ()) (.bv 1))
    (.case (.op TSig.test (.bv 0)) (.let₁ (.op (TSig.eprim false l) (.bv 3)) (.bv 0)) (.bv 3))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeExample
