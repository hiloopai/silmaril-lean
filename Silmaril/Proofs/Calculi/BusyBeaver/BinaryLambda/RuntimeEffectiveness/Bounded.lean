module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.RuntimeEffectiveness.Defs
public import Mathlib.Computability.RE
public import Cslib.Foundations.Relation.RelatesInSteps
import all Silmaril.Calculi.BusyBeaver.BinaryLambda.Effectiveness.Defs
import all Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.Effectiveness.TermCode
import all Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.RuntimeEffectiveness.Decode
import all Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.RuntimeEffectiveness.Step
import Silmaril.Calculi.BusyBeaver.BinaryLambda.Semantics.Thms

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Proofs

open Cslib.LambdaCalculus.LocallyNameless
open Primrec
open leftmostStep (height search)

attribute [local instance] certificatePrimcodable

private def normal (term : LTerm) : Bool := decide (term.countRedexes = 0)

private theorem primrec_normal : Primrec normal :=
  Primrec.eq.decide.comp primrec_countRedexes (const 0)

private def initial (word : List Bool) : Option LTerm :=
  (decodeTerm word).bind fun term => if term.LcAt 0 then some term else none

private theorem primrec_initial : Primrec initial :=
  option_bind primrec_decodeTerm <|
    (ite (Primrec.eq.comp (primrec_lcAt.comp (const 0) snd) (const true))
      (option_some.comp snd) (const none)).to₂

-- Normal forms are fixed points of the bounded simulation. Each tick before a
-- normal form performs one contraction, so its first arrival counts the cost.
private def tick (state : Option LTerm) : Option LTerm :=
  state.bind fun term =>
    if normal term then some term else search (height term) term

private theorem primrec_tick : Primrec tick :=
  option_bind Primrec.id <|
    (ite (Primrec.eq.comp (primrec_normal.comp snd) (const true))
      (option_some.comp snd) (primrec_contract.comp snd)).to₂

private def check (input : List Bool × Nat) : Bool :=
  (tick^[input.2] (initial input.1)).any normal

private theorem primrec_check : Primrec check :=
  primrec_optionAny
    (nat_iterate snd (primrec_initial.comp fst) (primrec_tick.comp snd).to₂)
    (primrec_normal.comp snd).to₂

private theorem initial_eq (word : List Bool) :
    initial word = (decode word).bind (fun term => if Closed term then some (toCSLib term) else none) := by
  rw [initial, decodeTerm_eq_map]
  cases decode word with
  | none => rfl
  | some term =>
    simp only [Option.map_some, Option.bind_some]
    simp only [← wellScoped_iff_lcAt]

private theorem tick_step {term next : Term} (closed : Closed term)
    (step : leftmostStep term = some next) :
    tick (some (toCSLib term)) = some (toCSLib next) := by
  have notNormal : ¬ BetaNormal term := fun hn =>
    Option.some_ne_none _ (step.symm.trans ((leftmostStep_eq_none_iff closed).mpr hn))
  change (toCSLib term).countRedexes ≠ 0 at notNormal
  have h := step
  simp only [leftmostStep, closed, ite_true] at h
  obtain ⟨target, hsearch, hconvert⟩ := Option.bind_eq_some_iff.mp h
  have eq := fromCSLib_eq_some_iff.mp hconvert
  simp [tick, normal, notNormal, hsearch, eq]

private theorem bounded_iff (budget : Nat) (term : Term) (closed : Closed term) :
    (tick^[budget] (some (toCSLib term))).any normal ↔
      ∃ steps result, steps ≤ budget ∧ HaltsIn term steps result := by
  induction budget generalizing term with
  | zero =>
    simp [HaltsIn, runFor, closed, normal, Untyped.Term.BetaNormal]
  | succ budget ih =>
    rw [Function.iterate_succ_apply]
    by_cases hn : BetaNormal term
    · have stays : tick (some (toCSLib term)) = some (toCSLib term) := by
        simp [tick, normal, show (toCSLib term).countRedexes = 0 from hn]
      rw [stays, ih term closed]
      exact iff_of_true ⟨0, term, Nat.zero_le _, closed, rfl, hn⟩
        ⟨0, term, Nat.zero_le _, closed, rfl, hn⟩
    · cases hstep : leftmostStep term with
      | none => exact (hn ((leftmostStep_eq_none_iff closed).mp hstep)).elim
      | some next =>
        have hclosed := leftmostStep_closed hstep
        rw [tick_step closed hstep, ih next hclosed]
        constructor
        · rintro ⟨steps, result, hle, hhalt⟩
          exact ⟨steps + 1, result, Nat.succ_le_succ hle, closed,
            by simpa [runFor, hstep] using hhalt.2.1, hhalt.2.2⟩
        · rintro ⟨steps, result, hle, hhalt⟩
          cases steps with
          | zero =>
            have eq : term = result := Option.some.inj hhalt.2.1
            exact (hn (eq.symm ▸ hhalt.2.2)).elim
          | succ steps =>
            exact ⟨steps, result, Nat.le_of_succ_le_succ hle, hclosed,
              by simpa [runFor, hstep] using hhalt.2.1, hhalt.2.2⟩

private theorem any_iterate_none (budget : Nat) : ¬ (tick^[budget] none).any normal := by
  induction budget with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, show tick none = none from rfl]
    exact ih

private theorem check_iff (input : List Bool × Nat) : check input ↔ HaltsWithin input.1 input.2 := by
  rcases input with ⟨word, budget⟩
  simp only [check, initial_eq, HaltsWithin]
  cases hd : decode word with
  | none => simp [any_iterate_none]
  | some term =>
    by_cases closed : Closed term
    · simpa [closed] using bounded_iff budget term closed
    · simp [closed, HaltsIn, any_iterate_none]

public theorem primrec_haltsWithin : PrimrecPred (fun p : List Bool × Nat => HaltsWithin p.1 p.2) :=
  (Primrec.eq.comp primrec_check (const true)).of_eq (fun p => check_iff p)

public theorem haltsWithin_iff_exact {word : List Bool} {budget : Nat} :
    HaltsWithin word budget ↔
      ∃ term steps result, decode word = some term ∧ Closed term ∧ steps ≤ budget ∧
        Relation.RelatesInSteps Untyped.Term.Leftmost (toCSLib term) (toCSLib result) steps ∧
        BetaNormal result := by
  constructor
  · rintro ⟨term, steps, result, hd, hb, hc, hr, hn⟩
    exact ⟨term, steps, result, hd, hc, hb, (runFor_eq_some_iff hc).mp hr, hn⟩
  · rintro ⟨term, steps, result, hd, hc, hb, hr, hn⟩
    exact ⟨term, steps, result, hd, hb, hc, (runFor_eq_some_iff hc).mpr hr, hn⟩

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Proofs
