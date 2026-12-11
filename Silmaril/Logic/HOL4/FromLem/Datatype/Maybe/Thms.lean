module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Maybe.Source
import Silmaril.Proofs.Logic.HOL4.FromLem.Datatype.MaybeSource
import Silmaril.Proofs.Logic.HOL4.FromLem.Datatype.Maybe

@[expose] public section

/-! # What the named option declarations implement -/

namespace Silmaril.Logic.HOL4.FromLem.Datatype.Maybe

open Lem

variable {O : TypeOps} (B : Library O) (fresh : O head = none)

theorem parsed : Verified B fresh :=
  Proofs.Logic.HOL4.FromLem.Datatype.parsed B fresh

theorem parsed_case (A C : Ty (pin B fresh).ops 0) :
    translateCase B fresh A C caseText = some (maybeT B fresh A C) :=
  Proofs.Logic.HOL4.FromLem.Datatype.parsed_case B fresh A C

example : (resolve [head, ⟨"other", "option"⟩] "option").isNone := by decide
example : ((resolve [head, ⟨"other", "option"⟩] "option$option").map Subtype.val) = some head := by decide
example : (lookup group Fin.elim0 plan (pin B fresh).library
    ((nName B fresh).declare (someScheme B fresh)) root no).isNone := rfl
example : (lookup group Fin.elim0 plan (pin B fresh).library
    ((nName B fresh).declare (noneScheme B fresh)) root yes).isNone := rfl

theorem missing_entails : (room (sig B fresh)).Entails {absentLaw B fresh .bool .bool} (missing B fresh) :=
  Proofs.Logic.HOL4.FromLem.Datatype.Maybe.missing_entails B fresh

theorem observed_entails : (room (sig B fresh)).Entails {presentLaw B fresh .bool .bool} (observed B fresh) :=
  Proofs.Logic.HOL4.FromLem.Datatype.Maybe.observed_entails B fresh

theorem kernel_observed : (kernelRoom (pin B fresh).ops).Entails
    (Term.lower '' {presentLaw B fresh .bool .bool}) (observed B fresh).lower :=
  (entails_lower_iff _ _).1 (observed_entails B fresh)

variable {B fresh} {T : Core.TypeModel} (h : group.Realizes T)
  (A C : Ty (pin B fresh).ops 0) (M : Model (ctors B fresh))

theorem distinct (std : Standard (pin B fresh).library M.families)
    (ok : Implements (bindings B fresh) h M (fun _ => A)) : Distinct M A :=
  Proofs.Logic.HOL4.FromLem.Datatype.Maybe.distinct M A h std ok

theorem install_laws (ok : Distinct M A) :
    (absentLaw B fresh A C).closed (install M) = true ∧
    (presentLaw B fresh A C).closed (install M) = true :=
  ⟨Proofs.Logic.HOL4.FromLem.Datatype.Maybe.model_none M A C ok,
    Proofs.Logic.HOL4.FromLem.Datatype.Maybe.model_some M A C ok⟩

/-- For an external interpretation, both branch equations at this instance
and agreement on the two constructors suffice for equality of functions. -/
theorem case_agrees (X : Model (sig B fresh)) (std : Standard (pin B fresh).library X.families)
    (agree : Implements (bindings B fresh) h (X.reduct (inclusion B fresh)) (fun _ => A))
    (hn : (absentLaw B fresh A C).closed X = true)
    (hj : (presentLaw B fresh A C).closed X = true) :
    HEq ((maybeT B fresh A C).closed X)
      (pattern h (params X.families (fun _ => A)) (Value X.families C)) :=
  Proofs.Logic.HOL4.FromLem.Datatype.Maybe.case_agrees A h C X std agree hn hj

variable (B fresh)

/-- Witness the hypotheses of case_agrees simultaneously at every instance. -/
theorem exists_model (sep : B.Separated) (I : Core.TypeModel) :
    ∃ X : Model (sig B fresh), @Standard _ (checked.install I) (pin B fresh).library X.families ∧
      (∀ a, Implements (bindings B fresh) (checked.realizes I) (X.reduct (inclusion B fresh)) (fun _ => a)) ∧
      ∀ a c, (absentLaw B fresh a c).closed X = true ∧ (presentLaw B fresh a c).closed X = true := by
  obtain ⟨N, std, ok⟩ := realized (bindings B fresh) checked I ((pin B fresh).separated sep)
  have atCtor a := implements_of_agrees (bindings B fresh) (checked.realizes I) N (fun _ => a) ok
  refine ⟨install N, std, ?_, fun a c => install_laws a c N (distinct _ a N std (atCtor a))⟩
  rw [show (install N).reduct (inclusion B fresh) = N from (cName B fresh).reduct_assign _ N _]; exact atCtor

theorem available : ∃ (O : TypeOps) (B : Library O), B.Separated ∧ O head = none := by
  obtain ⟨O, B, sep, _, free⟩ := exists_library_fresh 0
  exact ⟨O, B, sep, free head (by decide)⟩

end Silmaril.Logic.HOL4.FromLem.Datatype.Maybe
