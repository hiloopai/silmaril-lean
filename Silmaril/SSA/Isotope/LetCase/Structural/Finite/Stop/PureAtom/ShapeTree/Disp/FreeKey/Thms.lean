module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.FreeKey.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.Src.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.FreeKey

/-! # Dispatch keys on pure outputs

Pure test keys of `DispTree`/`DispSrc` are calls on canonical symbolic
values (`Free`), like request arguments: `case test(hash(x))` and
`let q = test(hash(x)) in …` with `hash` a declared-pure atom output.
- `caseProg_src`, `letProg_src`: source witnesses keyed on `test(hash(x))`.
- `complete`: the two programs are repaired-equivalent exactly when valid
  (`DispSrc.dispSrc_iff`).
- `retest_pruned`: under the pin `test(hash(x)) = inl ()`, after the
  request `r ← ping(x)`, testing `test(hash(x))` again is read with its known
  value, natively.
- `collide_separated`: `collideEnv` is separated, yet its slot `y` holds the
  code of `hash(x)`. Pins on the distinct keys `test(hash(x))` and `test(y)`
  are realized at every separated input environment but at no choice at
  `collideEnv` (`ExampleProofs.cd_realizable`, `ExampleProofs.cd_collide`,
  proof-level): keys are never identified because they may collide, and
  reflection under pins uses input environments.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.FreeKeyExample

open LocallyNameless (AbortEquiv Derivation)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

theorem pureSum : PureSum (α := Unit) (Φ := KOp) false := ExampleProofs.pureSum

theorem caseProg_src : DispSrc (false : Bool) oneAtom .unit caseProg := ExampleProofs.caseProg_src
theorem letProg_src : DispSrc (false : Bool) oneAtom .unit letProg := ExampleProofs.letProg_src

theorem complete (d₁ : Derivation KOp Γ₀ oneAtom caseProg .unit) (d₂ : Derivation KOp Γ₀ oneAtom letProg .unit) :
    AbortEquiv (false : Bool) Γ₀ oneAtom caseProg letProg .unit ↔ ValidAt false d₁ d₂ :=
  DispSrc.dispSrc_iff pureSum d₁ d₂ caseProg_src letProg_src

theorem retest_pruned : AbortEquiv (false : Bool) Γ₀ oneAtom (progOf retest) (progOf pruned) .unit :=
  ExampleProofs.retest_pruned

theorem collide_separated : Separated collideEnv := ExampleProofs.collide_separated

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.FreeKeyExample
