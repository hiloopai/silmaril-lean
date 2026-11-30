module

public import Silmaril.Logic.Checker.Defs
public import Silmaril.Logic.Smt.NelsonOppen.Search.Defs

@[expose] public section

/-! # Evidence for exhaustive arrangement refutation -/

namespace Silmaril.Logic.Smt.NelsonOppen

open Silmaril.Logic.Institution.Examples

variable {S : Type} {L R : Language S} {k : Nat} {Γ : Fin k → S} [DecidableEq S]
  {EL : List (FOL.Formula L.toFOL Γ) → Type}
  {ER : List (FOL.Formula R.toFOL Γ) → Type}

/-- Each arrangement needs evidence for a refutation of either one of its two components.
A missing entry explicitly leaves the arrangement unresolved. -/
abbrev RefutationEvidence
    (EL : List (FOL.Formula L.toFOL Γ) → Type) (ER : List (FOL.Formula R.toFOL Γ) → Type)
    (p : PureProblem L R Γ) :=
  (a : Arrangement Γ) → Option (Sum (EL (a.augment p.1)) (ER (a.augment p.2)))

/-- Check the supplied evidence for one pair of component problems. -/
def checkComponent
    {T : Set (FOL.Sentence L.toFOL)} {U : Set (FOL.Sentence R.toFOL)}
    (left : SoundChecker (fun Φ => ¬ SideSat T Γ Φ) EL)
    (right : SoundChecker (fun Ψ => ¬ SideSat U Γ Ψ) ER)
    (p : PureProblem L R Γ) : Option (Sum (EL p.1) (ER p.2)) → Bool
  | none => false
  | some (.inl e) => left.check p.1 e
  | some (.inr e) => right.check p.2 e

end Silmaril.Logic.Smt.NelsonOppen
