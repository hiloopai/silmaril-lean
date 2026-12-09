module

public import Silmaril.Languages.Starlark.Functions.Builtins.IntConversion.Operational.Defs
import Silmaril.Languages.Starlark.IntegerText.Thms
import Silmaril.Languages.Starlark.Binary64.Truncation.Thms
import Silmaril.Languages.Starlark.Lists.Iteration.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Binary64 (truncateInt truncatesInt_iff)
open Silmaril.Languages.Starlark.IntegerText (parse readsInteger_iff)
open Silmaril.Languages.Starlark.Functions (Actual)
open Silmaril.Languages.Starlark.Functions.Builtins
open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.Iteration (finishState)

private theorem outsideWord (n : Int) : (n < -2147483648 ∨ 2147483647 < n) ↔ ¬FitsBaseWord n := by omega

private theorem base_iff (base : Option Value) (out : Except Error Nat) :
    ChecksIntBase base out ↔ checkedIntBase base = out := by
  have integer (n : Int) : ChecksIntBase (some (.scalar (.int n))) (checkedIntBase (some (.scalar (.int n)))) := by
    simp only [checkedIntBase]
    split
    · exact .wordOverflow ((outsideWord n).mp (by assumption))
    · have fits : FitsBaseWord n := Classical.not_not.mp (mt (outsideWord n).mpr (by assumption))
      split
      · exact .valid fits (by assumption)
      · exact .rangeFault fits (by assumption)
  constructor
  · intro ran
    cases ran with
    | defaultBase => rfl
    | wordOverflow h => simp only [checkedIntBase, ite_eq_left ((outsideWord _).mpr h)]
    | rangeFault h valid => simp only [checkedIntBase, ite_eq_right (mt (outsideWord _).mp (by simpa using h)), ite_eq_right valid]
    | valid h valid => simp only [checkedIntBase, ite_eq_right (mt (outsideWord _).mp (by simpa using h)), ite_eq_left valid]
    | @typeFault value noInt =>
      cases value with
      | scalar x => cases x <;> first | rfl | exact (noInt _ rfl).elim
      | _ => rfl
  · rintro rfl
    cases base with
    | none => exact .defaultBase
    | some value =>
      cases value with
      | scalar x => cases x <;> first | exact integer _ | exact .typeFault (by intro _ h; cases h)
      | _ => exact .typeFault (by intro _ h; cases h)

private theorem text_iff (text : Value) (bytes : Array UInt8) (base : Nat) (out : Except Error Int) :
    ReadsIntText text bytes base out ↔ intText text bytes base = out := by
  have notLarge (h : bytes.size ≤ intTextLimit) : ¬ intTextLimit < bytes.size := Nat.not_lt.mpr h
  constructor
  · intro ran
    cases ran with
    | cutoff h => simp only [intText, ite_eq_left h]
    | numeral size n => simp only [intText, ite_eq_right (notLarge size), (readsInteger_iff ..).mp n]
    | invalid size bad =>
      simp only [intText, ite_eq_right (notLarge size)]
      cases parsed : parse base (bytes.toList.map Char.ofUInt8) with
      | none => rfl
      | some n => exact (bad n ((readsInteger_iff ..).mpr parsed)).elim
  · rintro rfl
    simp only [intText]
    split
    · exact .cutoff (by assumption)
    · have size := Nat.le_of_not_gt (by assumption : ¬ intTextLimit < bytes.size)
      cases parsed : parse base (bytes.toList.map Char.ofUInt8) with
      | none => exact .invalid size (fun n h => by have got := (readsInteger_iff ..).mp h; rw [parsed] at got; cases got)
      | some n => exact .numeral size ((readsInteger_iff ..).mpr parsed)

private theorem number_iff (operand : IntNumber) (out : Except Error Int) : IntNumbers operand out ↔ intNumber operand = out := by
  constructor
  · intro ran
    cases ran with
    | float h | infinity h | nan h => simp only [intNumber, (truncatesInt_iff ..).mp h]; rfl
    | _ => rfl
  · rintro rfl
    cases operand with
    | boolean flag => cases flag; exact .falseValue; exact .trueValue
    | integer n => exact .integer n
    | other value => exact .typeFault value
    | binary64 bits =>
      simp only [intNumber]
      cases truncate : truncateInt bits with
      | ok n => exact .float ((truncatesInt_iff ..).mpr truncate)
      | error error =>
        cases error
        · exact .infinity ((truncatesInt_iff ..).mpr truncate)
        · exact .nan ((truncatesInt_iff ..).mpr truncate)

theorem convertsInt_iff (value : Value) (base : Option Value) (out : Except Error Int) :
    ConvertsInt value base out ↔ convertInt value base = out := by
  constructor
  · intro ran
    cases ran with
    | explicitBase text someBase => simp only [convertInt, text, someBase, intNonText]
    | numeric text noneBase num => simp only [convertInt, text, noneBase, intNonText, (number_iff ..).mp num]
    | badBase text bad => simp only [convertInt, text, (base_iff ..).mp bad, bind, Except.bind]
    | text text valid read => simp only [convertInt, text, (base_iff ..).mp valid, (text_iff ..).mp read, bind, Except.bind]
  · rintro rfl
    unfold convertInt
    cases text : value.stringBytes? with
    | none => cases base with
      | none => exact .numeric text rfl ((number_iff ..).mpr rfl)
      | some => exact .explicitBase text rfl
    | some bytes =>
      simp only [bind, Except.bind]
      cases radix : checkedIntBase base with
      | error => exact .badBase text ((base_iff ..).mpr radix)
      | ok => exact .text text ((base_iff ..).mpr radix) ((text_iff ..).mpr rfl)

theorem intCalls_iff (actual : Actual) (state : State) (out : Outcome Value) :
    IntCalls actual state out ↔ intCall actual state = out := by
  constructor
  · intro ran
    cases ran with
    | bindFault h => simp only [intCall, intCallResult, h, bind, Except.bind]; rfl
    | convertFault h c | success h c =>
      simp only [intCall, intCallResult, h, (convertsInt_iff ..).mp c, bind, Except.bind]; rfl
  · rintro rfl
    simp only [intCall, intCallResult, bind, Except.bind]
    cases bound : unpackInt actual with
    | error => exact .bindFault bound
    | ok result =>
      obtain ⟨value, base⟩ := result
      dsimp only
      cases parsed : convertInt value base with
      | error => exact .convertFault bound ((convertsInt_iff ..).mpr parsed)
      | ok => exact .success bound ((convertsInt_iff ..).mpr parsed)

theorem intCall_state (actual : Actual) (state : State) : finishState (intCall actual state) = state := by
  have ran := (intCalls_iff actual state _).mpr rfl
  generalize intCall actual state = out at ran ⊢
  cases ran <;> rfl

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
