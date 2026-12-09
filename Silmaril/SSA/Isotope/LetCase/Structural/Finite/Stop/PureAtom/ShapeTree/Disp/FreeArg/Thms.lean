module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.FreeArg.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.Src.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.FreeArg

/-! # Pure atom and product outputs as request arguments

Request arguments of `DispSrc` (and `DispTree`) are canonical symbolic
values (`Free`): a declared-pure call with an atom or product result (no
sum) is an application node, not a request and not a choice. A pure bind is
a `beta` step.
- `viaBind_src`, `direct_src`, `nested_src`, `fstArg_src`, `original_src`:
  source witnesses, including the nested argument `hash(hash(x))` and the
  product projection `let (a, b) = pairOf(x) in a`.
- `viaBind_direct`: `y ← hash(x); send(y)` is natively `send(hash(x))`.
- `complete`: `viaBind` and `nested`, two independently given programs, are
  repaired-equivalent exactly when valid (`DispSrc.dispSrc_iff`).
- `hash_separates` (and `_native`): sending `hash(x)` differs from sending
  the original input `x`.
- `collide_separated`, `collide_not_injective`: separated slots alone do not
  make symbolic values injective (a slot may hold `hash(x)`'s code), which
  is why requests are compared at input environments.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.FreeArgExample

open LocallyNameless (AbortEquiv Derivation Equiv)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

theorem pureSum : PureSum (α := Unit) (Φ := FOp) false := ExampleProofs.pureSum

theorem viaBind_src : DispSrc (false : Bool) oneAtom .unit viaBind := ExampleProofs.viaBind_src
theorem direct_src : DispSrc (false : Bool) oneAtom .unit direct := ExampleProofs.direct_src
theorem nested_src : DispSrc (false : Bool) oneAtom .unit nested := ExampleProofs.nested_src
theorem fstArg_src : DispSrc (false : Bool) oneAtom .unit fstArg := ExampleProofs.fstArg_src
theorem original_src : DispSrc (false : Bool) oneAtom .unit original := ExampleProofs.original_src

theorem viaBind_direct : Equiv (false : Bool) Γ₀ oneAtom viaBind direct .unit := ExampleProofs.viaBind_direct

theorem complete (d₁ : Derivation FOp Γ₀ oneAtom viaBind .unit) (d₂ : Derivation FOp Γ₀ oneAtom nested .unit) :
    AbortEquiv (false : Bool) Γ₀ oneAtom viaBind nested .unit ↔ ValidAt false d₁ d₂ :=
  DispSrc.dispSrc_iff pureSum d₁ d₂ viaBind_src nested_src

theorem hash_separates (d₁ : Derivation FOp Γ₀ oneAtom direct .unit)
    (d₂ : Derivation FOp Γ₀ oneAtom original .unit) : ¬ ValidAt false d₁ d₂ :=
  ExampleProofs.hash_separates d₁ d₂

theorem hash_separates_native : ¬ AbortEquiv (false : Bool) Γ₀ oneAtom direct original .unit :=
  ExampleProofs.hash_separates_native

theorem collide_separated : Separated collideEnv := ExampleProofs.collide_separated

theorem collide_not_injective :
    ¬ Function.Injective (Free.eval (pe := (false : Bool)) collideEnv :
      Free FOp (false : Bool) twoAtom (.base ()) → CVal Unit FOp (.base ())) :=
  ExampleProofs.collide_not_injective

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.FreeArgExample
