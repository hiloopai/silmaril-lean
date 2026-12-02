module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Example

/-! # ANF programs over nested pure arguments

`progs_aprog`: each program has an `AProg` witness, one constructor per
node (`send(s(s(s0(x))))`, a product destructuring feeding a test key and a
request, and a test on the nested key `t2(s(s0(x)))`); no shape is
enumerated by hand. `complete`: any two of them are repaired-equivalent
exactly when valid. `nested_aprog`/`nested_complete`: requests whose
arguments are nested pure `case`, `let` and pairs, witnessed from ordinary
typings (`PExpr.of_typed`). `pure_complete`: two pure terms compared from
their typings alone.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ANFExample

open LocallyNameless (AbortEquiv Derivation)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

theorem progs_aprog (i : Fin 3) : AProg (false : Bool) oneAtom .unit (progs i) := ExampleProofs.progs_aprog i

theorem complete (i j : Fin 3) (d₁ : Derivation NOp Γ₀ oneAtom (progs i) .unit)
    (d₂ : Derivation NOp Γ₀ oneAtom (progs j) .unit) :
    AbortEquiv (false : Bool) Γ₀ oneAtom (progs i) (progs j) .unit ↔ ValidAt false d₁ d₂ :=
  AProg.aprog_iff ExampleProofs.pureSum ExampleProofs.pureShaped ExampleProofs.atomic d₁ d₂
    (progs_aprog i) (progs_aprog j)

theorem nested_aprog (i : Fin 3) : AProg (false : Bool) oneAtom .unit (nested i) :=
  ExampleProofs.nested_aprog i

/-- Completeness for requests on nested pure `case`/`let`/pair arguments. -/
theorem nested_complete (i j : Fin 3) (d₁ : Derivation NOp Γ₀ oneAtom (nested i) .unit)
    (d₂ : Derivation NOp Γ₀ oneAtom (nested j) .unit) :
    AbortEquiv (false : Bool) Γ₀ oneAtom (nested i) (nested j) .unit ↔ ValidAt false d₁ d₂ :=
  AProg.aprog_iff ExampleProofs.pureSum ExampleProofs.pureShaped ExampleProofs.atomic d₁ d₂
    (nested_aprog i) (nested_aprog j)

/-- Completeness for two pure terms from ordinary typings. -/
theorem pure_complete (d₁ : Derivation NOp Γ₀ oneAtom pureL (.product (.base ()) (.base ())))
    (d₂ : Derivation NOp Γ₀ oneAtom pureR (.product (.base ()) (.base ()))) :
    AbortEquiv (false : Bool) Γ₀ oneAtom pureL pureR (.product (.base ()) (.base ())) ↔ ValidAt false d₁ d₂ :=
  PExpr.pure_iff ExampleProofs.pureSum ExampleProofs.pureShaped ExampleProofs.atomic d₁ d₂
    ExampleProofs.pureL_pure ExampleProofs.pureR_pure

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ANFExample
