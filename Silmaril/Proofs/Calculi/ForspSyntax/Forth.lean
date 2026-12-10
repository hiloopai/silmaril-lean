module

public import Silmaril.Calculi.ForspSyntax.Forth

/-! # Conservativity of dictionary-first recognition -/

namespace Silmaril.Calculi.ForspSyntax.Proofs

open Forsp

variable {D P W : Type} (f : Forth.Recognizer D)
  (rules : Rules String W) (handler : ListHandler String D P W)

private theorem step_eq (c : ListConfig String D P W)
    (miss : ∀ x st, step rules handler c = .error (.unbound x) st → f x = none) :
    (letI := Forth.dictionary (P := P) f; step rules handler c) = step rules handler c := by
  obtain ⟨ctrl, st, k⟩ := c
  cases ctrl with
  | force v rest => cases v <;> rfl
  | code body =>
    cases body with
    | nil => cases k <;> rfl
    | sym | data | prim | closure => rfl
    | pair cmd rest i =>
      cases cmd with
      | nil | pair | data | prim | closure => rfl
      | sym x =>
        by_cases hx : x = rules.quote
        · simp [step, dispatch, hx]
        · cases hv : lookup x st.env with
          | some v => simp [step, dispatch, hx, EnvOps.lookup, hv]
          | none =>
            have no := miss x st (by simp [step, dispatch, hx, EnvOps.lookup, hv])
            simp [step, dispatch, hx, EnvOps.lookup, hv, no]

public theorem run_eq (fuel : Nat) (c : ListConfig String D P W)
    (miss : ∀ x st, run rules handler fuel c = .error (.unbound x) st → f x = none) :
    Forth.run f rules handler fuel c = run rules handler fuel c := by
  induction fuel generalizing c with
  | zero => rfl
  | succ n ih =>
    have hm : ∀ x st, step rules handler c = .error (.unbound x) st → f x = none :=
      fun x st he => miss x st (by simp [run, he])
    simp only [Forth.run, run, step_eq f rules handler c hm]
    cases he : step rules handler c with
    | error | done => rfl
    | more c' => exact ih c' (by simpa [run, he] using miss)

end Silmaril.Calculi.ForspSyntax.Proofs
