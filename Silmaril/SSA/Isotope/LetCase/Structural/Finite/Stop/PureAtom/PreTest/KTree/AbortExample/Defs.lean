module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.Norm.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.ShapeReply.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.NormExample.Defs

/-! # `abort` behind a non-returning request

A pure generator `g : () → ()`; requests `r_l : () → (() × ()) + unit`,
`s_m : () → ()` and **`halt_h : () → empty`**, which never replies; one input
`a`. `abort M` (for `M` of the empty type) runs `M` and never returns.

`t l m h`, a nested reply and case with **one aborting branch**, and work after
the `abort`:

  `case r_l(a) of`
  `  inl q => let (y, w) = q in`
  `    case test(g(y)) of inl _ => (let z = abort (halt_h(w)) in s_m(a)) | inr _ => y`
  `| inr _ => a`

- `u l m h`: the unreachable `s_m(a)` after the `abort` removed:
  `inl _ => abort (halt_h(w))`;
- `tB l m h`: the observable request `s_m(a)` moved **before** the `abort`:
  `inl _ => let _ = s_m(a) in abort (halt_h(w))`;
- `tR l m h`: the aborting branch replaced by a return: `inl _ => y`.

`TT` (for `t` and `u`), `TB` and `TR` are the expected keyed trees: the
`abort` branch is the terminal request node `halt_h(w)`, with no continuation.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeAbortExample

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open PreTest (KTree TSig FAssign)
open PreProd (PrSig)
open PreGenExample (Lv N)
open PreTestShapeReplyExample (R rtrg Δa)

set_option backward.isDefEq.respectTransparency false

/-- Reply types: `halt` (`none`) replies with the empty type; `r` and `s` as in
`PreTestShapeReplyExample`. -/
abbrev htrg : Option Bool → Ty Unit
  | none => .empty
  | some k => rtrg k

abbrev Sig := TSig Unit (fun _ => N) (fun _ => .atom ()) (Option Bool) (fun _ => Lv) (fun _ => N)
  htrg ()

abbrev KT {n : Nat} (Γ : BoundCtx (Ty Unit) n) : Type :=
  KTree Unit (fun _ => N) (fun _ => .atom ()) (Option Bool) (fun _ => Lv) (fun _ => N) htrg () Γ N

abbrev g : Sig := PrSig.gen ()
abbrev r (l : Lv) : Sig := TSig.eprim (some true) l
abbrev s (m : Lv) : Sig := TSig.eprim (some false) m
abbrev halt (h : Lv) : Sig := TSig.eprim none h

/-! ## Terms -/

/-- `case r_l(a) of inl q => let (y, w) = q in case test(g(y)) of inl _ => B | inr _ => y | inr _ => a`,
with the aborting branch `B` over `_, w, y, q, a`. -/
abbrev tK (l : Lv) (B : Tm Empty Sig 5) : Tm Empty Sig 1 :=
  .case (.op (r l) (.bv 0))
    (.let₂ (.bv 0) (.case (.op TSig.test (.op g (.bv 1))) B (.bv 2)))
    (.bv 1)

/-- `let z = abort (halt_h(w)) in s_m(a)`. -/
abbrev t (l m h : Lv) : Tm Empty Sig 1 :=
  tK l (.let₁ (.abort (.op (halt h) (.bv 1))) (.op (s m) (.bv 5)))

/-- `abort (halt_h(w))`. -/
abbrev u (l h : Lv) : Tm Empty Sig 1 := tK l (.abort (.op (halt h) (.bv 1)))

/-- `let _ = s_m(a) in abort (halt_h(w))`. -/
abbrev tB (l m h : Lv) : Tm Empty Sig 1 :=
  tK l (.let₁ (.op (s m) (.bv 4)) (.abort (.op (halt h) (.bv 2))))

/-- `y`: a return instead of the `abort`. -/
abbrev tR (l : Lv) : Tm Empty Sig 1 := tK l (.bv 2)

/-! ## Derivations -/

/-- `test(k)`. -/
abbrev dTest {n : Nat} {Γ : BoundCtx (Ty Unit) n} {k : Tm Empty Sig n} (dk : Derivation Sig Γ₀ Γ k N) :
    Derivation Sig Γ₀ Γ (.op TSig.test k) (.coprod .unit .unit) :=
  .op (f := TSig.test) dk

/-- The context `_, w, y, q, a` of the aborting branch. -/
abbrev Γ5 : BoundCtx (Ty Unit) 5 := (((Δa.snoc (.product N N)).snoc N).snoc N).snoc .unit

abbrev dtK (l : Lv) {B : Tm Empty Sig 5} (dB : Derivation Sig Γ₀ Γ5 B N) :
    Derivation Sig Γ₀ Δa (tK l B) N :=
  .case (A := .product N N) (B := .unit) (.op (f := r l) (.bv (ι := 0)))
    (.let₂ (A := N) (B := N) (.bv (ι := 0))
      (.case (A := (Ty.unit : Ty Unit)) (B := Ty.unit) (dTest (.op (f := g) (.bv (ι := 1)))) dB
        (.bv (ι := 2))))
    (.bv (ι := 1))

abbrev dt (l m h : Lv) : Derivation Sig Γ₀ Δa (t l m h) N :=
  dtK l (.let₁ (A := N) (.abort (C := N) (.op (f := halt h) (.bv (ι := 1))))
    (.op (f := s m) (.bv (ι := 5))))

abbrev du (l h : Lv) : Derivation Sig Γ₀ Δa (u l h) N :=
  dtK l (.abort (C := N) (.op (f := halt h) (.bv (ι := 1))))

abbrev dtB (l m h : Lv) : Derivation Sig Γ₀ Δa (tB l m h) N :=
  dtK l (.let₁ (A := N) (.op (f := s m) (.bv (ι := 4)))
    (.abort (C := N) (.op (f := halt h) (.bv (ι := 2)))))

abbrev dtR (l : Lv) : Derivation Sig Γ₀ Δa (tR l) N := dtK l (.bv (ι := 2))

/-! ## The expected keyed trees -/

/-- The slot `i`. -/
abbrev ret {n : Nat} {Γ : BoundCtx (Ty Unit) n} (i : Fin n) (hi : Γ.get i = N) : KT Γ :=
  .leaf (varDerivation i hi)

/-- `g(v)`. -/
abbrev gOf {n : Nat} {Γ : BoundCtx (Ty Unit) n} (v : Free Sig false Γ N) : Free Sig false Γ N :=
  .app (PrSig.gen () : Sig) rfl (prodTy_base ()) () (.here ()) v

abbrev va : Free Sig false Δa N := .var 0 () rfl

/-- The context `y, w, a` after the pair reply. -/
abbrev Γp : BoundCtx (Ty Unit) 3 := (Δa.snoc N).snoc N

/-- `a`. -/
abbrev retA : KT Δa := ret 0 rfl

/-- The continuations of `r_l`: `pc` on the pair reply, `a` on unit. -/
def contR (pc : KT Γp) : (σ : Shape R) → KT (σ.extend Δa).2
  | .inl (.pair (.atom _) (.atom _)) => pc
  | .inr .unit => retA

/-- The continuation of an atom reply. -/
def atomK {n : Nat} {Γ : BoundCtx (Ty Unit) n} (T : KT (Γ.snoc N)) : (σ : Shape N) → KT (σ.extend Γ).2
  | .atom _ => T

/-- `halt_h(v)`: the terminal request, no reply shape. -/
abbrev haltT {n : Nat} {Γ : BoundCtx (Ty Unit) n} (h : Lv) (v : Free Sig false Γ N) : KT Γ :=
  .req none h v (fun σ => nomatch σ)

/-- `t` and `u`: after the pair reply, the key `g(y)`; on `inl`, `halt_h(w)` and
nothing after it; on `inr`, `y`. -/
abbrev TT (l h : Lv) : KT Δa :=
  .req (some true) l va (contR (.test (gOf (.var 0 () rfl)) (haltT h (.var 1 () rfl)) (ret 0 rfl)))

/-- `tB`: `s_m(a)` first, then `halt_h(w)`. -/
abbrev TB (l m h : Lv) : KT Δa :=
  .req (some true) l va (contR (.test (gOf (.var 0 () rfl))
    (.req (some false) m (.var 2 () rfl) (atomK (haltT h (.var 2 () rfl)))) (ret 0 rfl)))

/-- `tR`: `y` on both branches of the test. -/
abbrev TR (l : Lv) : KT Δa :=
  .req (some true) l va (contR (.test (gOf (.var 0 () rfl)) (ret 0 rfl) (ret 0 rfl)))

/-- The identity assignment of `a`. -/
abbrev σa : FAssign Sig Δa Δa := FAssign.ofAtomic PreTestBTreeNormExample.Δa_atom

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeAbortExample
