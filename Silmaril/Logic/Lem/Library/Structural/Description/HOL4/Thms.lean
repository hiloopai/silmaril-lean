module

public import Silmaril.Logic.Lem.Library.Structural.Description.HOL4.Defs
public import Silmaril.Logic.Lem.Library.Structural.FunctionExtra
import Silmaril.Proofs.Logic.Lem.Library.Structural.Description.HOL4

/-! # Lifted unique choice agrees with the parsed Function_extra export -/

public section
namespace Silmaril.Logic.HOL4.FromLem.Datatype.Maybe
open Lem.Library.Structural.Description (unique)

variable {O : TypeOps} (B : Library O) (fresh : O head = none)
  (A : Ty (pin B fresh).ops 0) {Γ : List (Ty (pin B fresh).ops 0)}

variable {B fresh} (X : Model (sig B fresh)) (ρ : Env X.families Γ)
  (p : Value X.families A → Bool)

/-- Compute the term even when the target constructors overlap. -/
theorem description_eq :
    (descriptionT B fresh A).denote X ρ p =
      (unique p).elim ((noneT B fresh A).closed X) ((someT B fresh A).closed X) :=
  Proofs.description_eq ..

/-- Precisely the constructor injections are needed for the source specification. -/
theorem description_iff :
    (descriptionLaw B fresh A).closed X = true ↔ Distinct (X.reduct (inclusion B fresh)) A :=
  Proofs.law_iff ..

/-- The two sentences have the same truth value in every HOL4 interpretation. -/
theorem description_distinct :
    (descriptionLaw B fresh A).closed X = (distinctLaw B fresh A).closed X :=
  Proofs.sentences ..

/-- The sorted HOL institution validates the interpreted specification under
the two constructor equations. -/
theorem description_lower :
    (kernelRoom (pin B fresh).ops).Entails (Term.lower '' {distinctLaw B fresh A})
      (descriptionLaw B fresh A).lower := by
  apply (entails_lower_iff _ _).1
  rintro ⟨Y⟩ ok
  exact (description_distinct A Y).trans (ok _ rfl)

theorem description_model (sep : B.Separated) (I : Lem.Core.TypeModel) :
    ∃ Y : Model (sig B fresh), ∀ a, (descriptionLaw B fresh a).closed Y = true := by
  obtain ⟨Y, std, ok, _⟩ := exists_model B fresh sep I
  exact ⟨Y, fun a => (description_iff a Y).2 (distinct _ a _ std (ok a))⟩

variable {D : Lem.Core.TypeModel}
    (h : (Lem.Library.Structural.Maybe.group Lem.Library.Structural.Source.old).Realizes D)

/-- Match the named logical export at the full target payload carrier. The
option result is transported by its two target constructors. -/
theorem parsed_description :
    let δ : Lem.Core.TyEnv 1 := fun _ => ⟨Value X.families A, @HOL.defaultValue _ X.families.toHOL A.lower⟩
    (descriptionT B fresh A).closed X p =
      (Lem.Library.Structural.Maybe.unpack h (fun _ => δ 0)
        ((Lem.Library.Structural.Description.Source.ref h .hol (.inl rfl)).apply δ p)).elim
          ((noneT B fresh A).closed X) ((someT B fresh A).closed X) := by
  dsimp only
  erw [Lem.Library.Structural.Description.Source.equation, Lem.Library.Structural.Description.meaning,
    Lem.Library.Structural.Maybe.unpack_pack]
  exact description_eq A X _ p

end Silmaril.Logic.HOL4.FromLem.Datatype.Maybe
