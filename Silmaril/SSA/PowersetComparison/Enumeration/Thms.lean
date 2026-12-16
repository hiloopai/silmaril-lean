module

public import Silmaril.SSA.PowersetComparison.Enumeration.Defs

import Silmaril.Proofs.SSA.PowersetComparison.Enumeration

/-! Transfer the existing pure non-enumerability template to
Neel Krishnaswami's powerset model, including arbitrary pure interpretations. -/

public section

namespace Silmaril.SSA.PowersetComparison.Enumeration

open _root_.SSA Nom SepAlg AssertionPowerset AssertionCompleteness.Schema
open Silmaril.Relational.UB
open Nat.Partrec (Code)

theorem numeric_valid : numeric.Valid :=
  Proofs.numeric_valid

variable {H N W : Type} [SepAlg H] [DecidableEq N] [Infinite N] [NomSepAlg N W]
  {C : Spec H S} {I : Ref.Model N S W} {f : Pure.DataMap C I}

/-- On a pure closed unit-exit program, equivalence to a silent back
edge transfers in both directions. No assertions or actions are needed. -/
theorem equivalent_spin (h : Pure.Preserves f) {r : Reg S [] (.arr .unit)}
    (hr : AssertionCompleteness.Schema.Pure r) :
    C.Equivalent r spin (fun _ _ => Set.univ) (fun _ _ => Set.univ) ↔
      AssertionCompleteness.Equivalent (AssertionCompleteness.realize I r) AssertionCompleteness.spin :=
  Proofs.equivalent_spin h hr

/-- C0 for any class containing the numerical finite-heap model, including
the singleton class and all interpretations of the pure instructions. -/
theorem template :
    ∃ t : Template, (∀ n, AssertionCompleteness.Schema.Pure (t.region n)) ∧
      ∀ (K : Interpretation → Prop), K witness →
        ∀ n, Valid t K n ↔ ¬ ((Denumerable.ofNat Code n).eval 0).Dom :=
  Proofs.template

/-- The input is just the number of repetitions of one fixed piece of syntax.
See also AssertionCompleteness.Schema.Template.computable_region. -/
theorem not_enumerable :
    ∃ t : Template, (∀ n, AssertionCompleteness.Schema.Pure (t.region n)) ∧
      ∀ (K : Interpretation → Prop), K witness → ¬ REPred (Valid t K) :=
  Proofs.not_enumerable

end Silmaril.SSA.PowersetComparison.Enumeration
