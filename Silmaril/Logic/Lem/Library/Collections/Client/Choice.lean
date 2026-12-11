module

public import Silmaril.Logic.Lem.Library.Collections.Client.Choice.Source
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Choice

/-! # Empty-set and choice claims in the two Standard links and induced target theories -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Choice
open Development Elaboration
attribute [local irreducible] linked prepared
noncomputable section
variable (isa : Bool)

theorem proved : views isa = sites True True True True True True :=
  Proofs.proved isa

theorem lookup {k : Key} (h : k ∈ keys) :
    Shallow.proposition? (linked isa).development k = some True := Proofs.lookup isa h

def goal (k : Key) (h : k ∈ keys) := Shallow.NamedObligation.ofEquation (lookup isa h)

theorem holds {k} (h : k ∈ keys) : (goal isa k h).Holds :=
  ((goal isa k h).holds_eq (lookup isa h)).mpr trivial

theorem hol4_holds (V : HOL4.FromLem.Family.Supply) {k} (h : k ∈ keys) :
    ((hol4 V).I.obj (adapted (linked false).development)).Entails ∅
      (HOL4.FromLem.Family.sentence V (goal false k h).claim.sentence) :=
  (obligation_target_iff _ ((toHOL4 V).ρ.app _) (hol4_expansive V _)).mp (holds false h)

theorem isabelle_holds {k} (h : k ∈ keys) :
    (isabelle.I.obj (adapted (linked true).development)).Entails ∅
      (ToIsabelle.translate (goal true k h).claim.sentence) :=
  (obligation_target_iff _ (toIsabelle.ρ.app _) (isabelle_expansive _)).mp (holds true h)

end
end Silmaril.Logic.Lem.Library.Collections.Client.Choice
