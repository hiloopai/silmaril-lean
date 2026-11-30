module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Semantics.Defs
public import Cslib.Foundations.Relation.Defs
import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.FullBetaConfluence

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Proofs

open Cslib.LambdaCalculus.LocallyNameless.Untyped.Term (FullBeta lcAt_iff_LC confluent_fullBeta)
open Relation (ReflTransGen)

public theorem fromCSLib_eq_some_iff {source : CSLibTerm} {term : Term} :
    fromCSLib source = some term ↔ toCSLib term = source := by
  induction source generalizing term with
  | bvar | fvar => cases term <;> simp [fromCSLib, toCSLib, eq_comm]
  | abs body ih =>
    cases term <;> simp [fromCSLib, toCSLib, Option.map_eq_some_iff, ih]
  | app fn arg ihFn ihArg =>
    cases term <;> simp [fromCSLib, toCSLib, Option.bind_eq_some_iff, ihFn, ihArg]

public theorem toCSLib_fv (term : Term) : (toCSLib term).fv = ∅ := by
  induction term <;> simp [toCSLib, *]

public theorem exists_toCSLib_iff (source : CSLibTerm) :
    (∃ term, toCSLib term = source) ↔ source.fv = ∅ := by
  constructor
  · rintro ⟨term, rfl⟩
    exact toCSLib_fv term
  · induction source with
    | bvar i => exact fun _ => ⟨.var i, rfl⟩
    | fvar x => simp
    | abs body ih =>
      intro h
      obtain ⟨term, rfl⟩ := ih h
      exact ⟨.lam term, rfl⟩
    | app fn arg ihFn ihArg =>
      intro h
      have ⟨hFn, hArg⟩ := Finset.union_eq_empty.mp h
      obtain ⟨fn, rfl⟩ := ihFn hFn
      obtain ⟨arg, rfl⟩ := ihArg hArg
      exact ⟨.app fn arg, rfl⟩

public theorem wellScoped_iff_lcAt (depth : Nat) (term : Term) :
    WellScoped depth term ↔ (toCSLib term).LcAt depth := by
  induction term generalizing depth <;> simp [WellScoped, toCSLib, *]

public theorem closed_iff_lc (term : Term) : Closed term ↔ (toCSLib term).LC :=
  (wellScoped_iff_lcAt 0 term).trans (lcAt_iff_LC _)

public theorem exists_closed_toCSLib_iff (source : CSLibTerm) :
    (∃ term, Closed term ∧ toCSLib term = source) ↔ source.LC ∧ source.fv = ∅ := by
  constructor
  · rintro ⟨term, closed, rfl⟩
    exact ⟨(closed_iff_lc term).mp closed, toCSLib_fv term⟩
  · rintro ⟨lc, fv⟩
    obtain ⟨term, rfl⟩ := (exists_toCSLib_iff source).mpr fv
    exact ⟨term, (closed_iff_lc term).mpr lc, rfl⟩

public theorem betaStep_closed {source target : Term} (h : BetaStep source target) :
    Closed source ∧ Closed target :=
  ⟨(closed_iff_lc _).mpr (FullBeta.step_lc_l h), (closed_iff_lc _).mpr (FullBeta.step_lc_r h)⟩

public theorem betaSteps_toCSLib {source target : Term} (h : BetaSteps source target) :
    ReflTransGen FullBeta (toCSLib source) (toCSLib target) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail step

public theorem liftFullBeta {source : Term} {target : CSLibTerm}
    (h : ReflTransGen FullBeta (toCSLib source) target) :
    ∃ term, toCSLib term = target ∧ BetaSteps source term := by
  induction h with
  | refl => exact ⟨source, rfl, .refl⟩
  | tail _ step ih =>
    obtain ⟨mid, rfl, steps⟩ := ih
    have noFree := Finset.subset_empty.mp ((FullBeta.step_not_fv step).trans_eq (toCSLib_fv mid))
    obtain ⟨term, rfl⟩ := (exists_toCSLib_iff _).mpr noFree
    exact ⟨term, rfl, steps.tail step⟩

public theorem toCSLib_injective : Function.Injective toCSLib := by
  intro source target h
  have hs := fromCSLib_eq_some_iff.mpr (rfl : toCSLib source = toCSLib source)
  have ht := fromCSLib_eq_some_iff.mpr h.symm
  exact Option.some.inj (hs.symm.trans ht)

public theorem betaSteps_iff {source target : Term} :
    BetaSteps source target ↔ ReflTransGen FullBeta (toCSLib source) (toCSLib target) := by
  refine ⟨betaSteps_toCSLib, fun h => ?_⟩
  obtain ⟨term, hterm, steps⟩ := liftFullBeta h
  cases toCSLib_injective hterm
  exact steps

public theorem betaSteps_closed {source target : Term} (h : BetaSteps source target)
    (closed : Closed source) : Closed target := by
  cases h with
  | refl => exact closed
  | tail _ step => exact (betaStep_closed step).2

public theorem betaStep_confluent : Relation.Confluent BetaStep := by
  intro source first second hFirst hSecond
  obtain ⟨join, hFirst', hSecond'⟩ := confluent_fullBeta (betaSteps_toCSLib hFirst)
    (betaSteps_toCSLib hSecond)
  obtain ⟨term, rfl, joinFirst⟩ := liftFullBeta hFirst'
  exact ⟨term, joinFirst, betaSteps_iff.mpr hSecond'⟩

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Proofs
