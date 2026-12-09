module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Typed.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.NormExample.Defs

/-! # Written λSSA that shares a generator result and repeats a test across a request

The signature of `PreTestKTreeReqExample`: a pure generator `g : () → ()`, the
pure test `test : () → unit + unit`, requests `s_m : () → ()`, input `a`.

Sharing a generator result across the request `s_m`:
  `shareLet m`       = `let x = g(a) in let y = s_m(x) in br (x, y)`
  `shareRecompute m` = `let y = s_m(g(a)) in br (g(a), y)`

Repeating a test of `g(a)` across the request `s_m`:
  `pruneTwice m` = `case test(g(a)) of`
                   `  inl _ => let y = s_m(a) in`
                   `      case test(g(a)) of inl _ => br y | inr _ => br a`
                   `| inr _ => br a`
  `pruneOnce m`  = `case test(g(a)) of inl _ => (let y = s_m(a) in br y) | inr _ => br a`
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native.PureReplayExample

open LetCase.Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestShapeReplyExample (Δa)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeReqExample (Sig)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeNormExample (g s dTest)

set_option backward.isDefEq.respectTransparency false

/-- `let x = g(a) in let y = s_m(x) in br (x, y)`: the generator result is
bound once and used before and after the request. -/
abbrev shareLet (m : Lv) : Code Sig Δa (.product N N) :=
  .let₁ ⟨_, .op (f := g) (.bv (ι := 0))⟩
    (.let₁ ⟨_, .op (f := s m) (.bv (ι := 0))⟩ (.br ⟨_, .pair (.bv (ι := 1)) (.bv (ι := 0))⟩))

/-- `let y = s_m(g(a)) in br (g(a), y)`: the generator is applied again after
the request. -/
abbrev shareRecompute (m : Lv) : Code Sig Δa (.product N N) :=
  .let₁ ⟨_, .op (f := s m) (.op (f := g) (.bv (ι := 0)))⟩
    (.br ⟨_, .pair (.op (f := g) (.bv (ι := 1))) (.bv (ι := 0))⟩)

/-- `test(g(a))` before the request `s_m(a)` and again after it. -/
abbrev pruneTwice (m : Lv) : Code Sig Δa N :=
  .case ⟨_, dTest (.op (f := g) (.bv (ι := 0)))⟩
    (.let₁ ⟨_, .op (f := s m) (.bv (ι := 1))⟩
      (.case ⟨_, dTest (.op (f := g) (.bv (ι := 2)))⟩ (.br ⟨_, .bv (ι := 1)⟩) (.br ⟨_, .bv (ι := 3)⟩)))
    (.br ⟨_, .bv (ι := 1)⟩)

/-- The repeated test pruned to its `inl` branch. -/
abbrev pruneOnce (m : Lv) : Code Sig Δa N :=
  .case ⟨_, dTest (.op (f := g) (.bv (ι := 0)))⟩
    (.let₁ ⟨_, .op (f := s m) (.bv (ι := 1))⟩ (.br ⟨_, .bv (ι := 0)⟩))
    (.br ⟨_, .bv (ι := 1)⟩)

end Silmaril.Isotope.LambdaSSA.Acyclic.Native.PureReplayExample
