module

public import Silmaril.Logic.Isabelle.Logics.FOL.Coding.Thms
public import Silmaril.Logic.Isabelle.Logics.FOL.Semantics.Thms
public import Silmaril.Logic.Consequence.Derivation.Thms

/-! # Isabelle/FOL native rules and ordinary first-order interpretations -/

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.FOL

open Institution.Examples

theorem sound {Γ j} (d : system.derives Γ j) (M : Model) (h : ∀ p ∈ Γ, p.ValidIn M) :
    j.ValidIn M :=
  Consequence.DerivationSystem.derives_soundFor locallySound _ _ d M h

theorem sat_iff (M : UFOL.Structure signature) (P : Formula 0) :
    (UFOL.institution.obj signature).Sat M P.toUFOL ↔ holds (models M) Fin.elim0 P :=
  holds_toUFOL M _ P

/-- At every scope, each round trip preserves the meaning of the original formula. -/
theorem roundtrip {k} (M : UFOL.Structure signature) (η : Fin k → M.carrier) (P : Formula k) :
    holds (models M) η (Formula.ofUFOL P.toUFOL) ↔ holds (models M) η P :=
  (holds_ofUFOL M η _).trans (holds_toUFOL M η P)

theorem ufol_roundtrip {k} (M : UFOL.Structure signature) (η : Fin k → M.carrier)
    (P : UFOL.Formula signature k) :
    (Formula.ofUFOL P).toUFOL.Holds M η ↔ P.Holds M η :=
  (holds_toUFOL M η _).trans (holds_ofUFOL M η P)

end Silmaril.Logic.Isabelle.Logics.FOL
