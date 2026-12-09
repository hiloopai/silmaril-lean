module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Typed.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.NormExample.Defs

/-! # A pair whose second component is a request, under a request

The signature of `PreTestKTreeReqExample` (requests `s_m : () → ()`), input `a`:
  `codeP l m` = `br (s_m(a), s_l(a))`
The first component `s_m(a)` is itself a request; the second component's
request label `l` is the one compared. The written code is the reified
rendering of `pairT l m` (`Code.ofLetCase (dPair l m)`).
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native.PairExample

open LetCase.LocallyNameless (Derivation)
open LetCase.Structural.Reply (Γ₀)
open LetCase.Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestShapeReplyExample (Δa)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeReqExample (Sig)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeNormExample (s)

set_option backward.isDefEq.respectTransparency false

/-- `(s_m(a), s_l(a))`. -/
abbrev pairT (l m : Lv) : LetCase.LocallyNameless.Tm Empty Sig 1 :=
  .pair (.op (s m) (.bv 0)) (.op (s l) (.bv 0))

abbrev dPair (l m : Lv) : Derivation Sig Γ₀ Δa (pairT l m) (.product N N) :=
  .pair (.op (f := s m) (.bv (ι := 0))) (.op (f := s l) (.bv (ι := 0)))

/-- `br (s_m(a), s_l(a))`. -/
abbrev codeP (l m : Lv) : Code Sig Δa (.product N N) := .br ⟨_, dPair l m⟩

end Silmaril.Isotope.LambdaSSA.Acyclic.Native.PairExample
