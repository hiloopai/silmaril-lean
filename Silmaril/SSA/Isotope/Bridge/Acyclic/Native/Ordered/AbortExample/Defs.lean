module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Typed.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.AbortExample.Defs

/-! # Written λSSA with a request whose reply type is empty

The signature of `PreTestKTreeAbortExample`: a pure generator `g`, requests
`r_l : () → (() × ()) + unit`, `s_m : () → ()` and **`halt_h : () → empty`**,
input `a`. Written structured code over the frame
  `case r_l(a) of`
  `  inl q => let (y, w) = q in case test(g(y)) of inl _ => B | inr _ => br y`
  `| inr _ => br a`
with the branch `B`:
- `codeT l m h`: `join z = halt_h(w) in br s_m(a)`: a request with an empty
  reply, **followed by unreachable code**;
- `codeU l h`: `br (abort (halt_h(w)))`: it aborts directly (compiles to
  `PreTestKTreeAbortExample.u`);
- `codeTB l m h`: `join v = s_m(a) in br (abort (halt_h(w)))`: the observable
  request moved before the `abort` (compiles to `PreTestKTreeAbortExample.tB`).
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native.AbortExample

open LetCase.Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestShapeReplyExample (Δa)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeAbortExample (Sig g r s halt dTest Γ5)

set_option backward.isDefEq.respectTransparency false

/-- The frame, with the branch `B` over `_, w, y, q, a`. -/
abbrev frame (l : Lv) (B : Code Sig Γ5 N) : Code Sig Δa N :=
  .case (A := .product N N) (B := .unit) ⟨_, .op (f := r l) (.bv (ι := 0))⟩
    (.let₂ (A := N) (B := N) ⟨_, .bv (ι := 0)⟩
      (.case (A := .unit) (B := .unit) ⟨_, dTest (.op (f := g) (.bv (ι := 1)))⟩ B
        (.br ⟨_, .bv (ι := 2)⟩)))
    (.br ⟨_, .bv (ι := 1)⟩)

/-- `join z = halt_h(w) in br s_m(a)`: unreachable code after an empty reply. -/
abbrev codeT (l m h : Lv) : Code Sig Δa N :=
  frame l (.join (.br ⟨_, .op (f := halt h) (.bv (ι := 1))⟩) (.br ⟨_, .op (f := s m) (.bv (ι := 5))⟩))

/-- `br (abort (halt_h(w)))`. -/
abbrev codeU (l h : Lv) : Code Sig Δa N :=
  frame l (.br ⟨_, .abort (C := N) (.op (f := halt h) (.bv (ι := 1)))⟩)

/-- `join v = s_m(a) in br (abort (halt_h(w)))`. -/
abbrev codeTB (l m h : Lv) : Code Sig Δa N :=
  frame l (.join (.br ⟨_, .op (f := s m) (.bv (ι := 4))⟩)
    (.br ⟨_, .abort (C := N) (.op (f := halt h) (.bv (ι := 2)))⟩))

end Silmaril.Isotope.LambdaSSA.Acyclic.Native.AbortExample
