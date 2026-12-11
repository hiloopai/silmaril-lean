module

public import Silmaril.Logic.Lem.Library.Collections.Client.MapClaims.Source
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.MapClaims

/-! # Failure of Map.all_0 and Map.all_2 under their ordinary definition -/

public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.MapClaims
open Elaboration
open scoped Shallow

variable (t : Surface.Target) (on : t = .hol ∨ t = .isabelle) (bad : Bool)

/-- The exact Boolean result. No equation about lookup, key equality or
numeral conversion is needed for the counterexample. -/
theorem refuted : result t on bad = false := Proofs.refuted t on bad

theorem not_holds : ¬ (goal t on bad).Holds := Proofs.not_holds t on bad

open Development
theorem hol4_refuted (V : HOL4.FromLem.Family.Supply) :
    ¬ ((hol4 V).I.obj (adapted (linked .hol (.inl rfl)).development)).Entails ∅
      (HOL4.FromLem.Family.sentence V (goal .hol (.inl rfl) bad).claim.sentence) :=
  mt (obligation_target_iff _ ((toHOL4 V).ρ.app _) (hol4_expansive V _)).mpr (not_holds .hol (.inl rfl) bad)

theorem isabelle_refuted :
    ¬ (isabelle.I.obj (adapted (linked .isabelle (.inr rfl)).development)).Entails ∅
      (ToIsabelle.translate (goal .isabelle (.inr rfl) bad).claim.sentence) :=
  mt (obligation_target_iff _ (toIsabelle.ρ.app _) (isabelle_expansive _)).mpr (not_holds .isabelle (.inr rfl) bad)

end Silmaril.Logic.Lem.Library.Collections.Client.MapClaims
