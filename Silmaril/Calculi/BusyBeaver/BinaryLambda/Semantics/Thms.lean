module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Semantics.Defs
public import Cslib.Foundations.Relation.RelatesInSteps
public import Cslib.Foundations.Relation.Defs
import Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.Bridge
import Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.Leftmost

public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda

open Cslib.LambdaCalculus.LocallyNameless.Untyped.Term (FullBeta Leftmost)
open Relation (ReflTransGen RelatesInSteps)

/-- Successful conversion back to BLC characterizes the original CSLib syntax. -/
theorem fromCSLib_eq_some_iff {source : CSLibTerm} {term : Term} :
    fromCSLib source = some term ↔ toCSLib term = source :=
  Proofs.fromCSLib_eq_some_iff

@[simp] theorem fromCSLib_toCSLib (term : Term) : fromCSLib (toCSLib term) = some term :=
  fromCSLib_eq_some_iff.mpr rfl

theorem toCSLib_injective : Function.Injective toCSLib := Proofs.toCSLib_injective

@[simp] theorem toCSLib_fv (term : Term) : (toCSLib term).fv = ∅ :=
  Proofs.toCSLib_fv term

/-- Precisely the terms without named free variables can be represented in BLC syntax. -/
theorem exists_toCSLib_iff (source : CSLibTerm) :
    (∃ term, toCSLib term = source) ↔ source.fv = ∅ :=
  Proofs.exists_toCSLib_iff source

/-- The two scope checks agree at every binder depth. -/
theorem wellScoped_iff_lcAt (depth : Nat) (term : Term) :
    WellScoped depth term ↔ (toCSLib term).LcAt depth :=
  Proofs.wellScoped_iff_lcAt depth term

theorem closed_iff_lc (term : Term) : Closed term ↔ (toCSLib term).LC :=
  Proofs.closed_iff_lc term

/-- Closed BLC terms correspond to locally closed CSLib terms with no named free variables. -/
theorem exists_closed_toCSLib_iff (source : CSLibTerm) :
    (∃ term, Closed term ∧ toCSLib term = source) ↔ source.LC ∧ source.fv = ∅ :=
  Proofs.exists_closed_toCSLib_iff source

theorem betaStep_closed {source target : Term} (h : BetaStep source target) :
    Closed source ∧ Closed target := Proofs.betaStep_closed h

theorem betaSteps_closed {source target : Term} (h : BetaSteps source target)
    (closed : Closed source) : Closed target := Proofs.betaSteps_closed h closed

/-- Full β-reachability agrees with CSLib, including across intermediate terms. -/
theorem betaSteps_iff {source target : Term} :
    BetaSteps source target ↔ ReflTransGen FullBeta (toCSLib source) (toCSLib target) :=
  Proofs.betaSteps_iff

theorem betaStep_confluent : Relation.Confluent BetaStep := Proofs.betaStep_confluent

/-- The executable step contracts exactly CSLib's leftmost redex on closed inputs. -/
theorem leftmostStep_eq_some_iff {source target : Term} :
    leftmostStep source = some target ↔
      Closed source ∧ Leftmost (toCSLib source) (toCSLib target) :=
  Proofs.leftmostStep_eq_some_iff

theorem leftmostStep_betaStep {source target : Term} (h : leftmostStep source = some target) :
    BetaStep source target := Proofs.leftmostStep_betaStep h

theorem leftmostStep_closed {source target : Term} (h : leftmostStep source = some target) :
    Closed target := (betaStep_closed (leftmostStep_betaStep h)).2

theorem leftmost_deterministic {source first second : Term} (closed : Closed source)
    (left : Leftmost (toCSLib source) (toCSLib first))
    (right : Leftmost (toCSLib source) (toCSLib second)) : first = second :=
  Option.some.inj ((leftmostStep_eq_some_iff.mpr ⟨closed, left⟩).symm.trans
    (leftmostStep_eq_some_iff.mpr ⟨closed, right⟩))

theorem leftmostStep_eq_none_iff {source : Term} (closed : Closed source) :
    leftmostStep source = none ↔ BetaNormal source := Proofs.leftmostStep_eq_none_iff closed

theorem betaNormal_iff_no_betaStep {term : Term} (closed : Closed term) :
    BetaNormal term ↔ ∀ next, ¬ BetaStep term next := Proofs.betaNormal_iff_no_betaStep closed

/-- Full β-reduction has at most one reachable normal form. -/
theorem betaNormal_unique {source first second : Term}
    (firstSteps : BetaSteps source first) (secondSteps : BetaSteps source second)
    (firstNormal : BetaNormal first) (secondNormal : BetaNormal second) : first = second :=
  Proofs.betaNormal_unique firstSteps secondSteps firstNormal secondNormal

theorem runFor_closed {source target : Term} {steps : Nat}
    (h : runFor steps source = some target) (closed : Closed source) : Closed target :=
  Proofs.runFor_closed h closed

/-- The step budget is exactly the number of upstream leftmost β-contractions. -/
theorem runFor_eq_some_iff {source target : Term} {steps : Nat} (closed : Closed source) :
    runFor steps source = some target ↔
      RelatesInSteps Leftmost (toCSLib source) (toCSLib target) steps :=
  Proofs.runFor_eq_some_iff closed

/-- Leftmost evaluation reaches a given full β-normal form exactly when a closed
term can reach that form by full β-reduction. -/
theorem exists_haltsIn_iff {source target : Term} :
    (∃ steps, HaltsIn source steps target) ↔
      Closed source ∧ BetaSteps source target ∧ BetaNormal target :=
  Proofs.exists_haltsIn_iff

theorem halts_iff_exists_betaNormal {term : Term} :
    Halts term ↔ Closed term ∧ ∃ result, BetaSteps term result ∧ BetaNormal result :=
  Proofs.halts_iff_exists_betaNormal

theorem haltsIn_unique {source first second : Term} {n m : Nat}
    (h : HaltsIn source n first) (h' : HaltsIn source m second) : n = m ∧ first = second :=
  Proofs.haltsIn_unique h h'

end Silmaril.Calculi.BusyBeaver.BinaryLambda
