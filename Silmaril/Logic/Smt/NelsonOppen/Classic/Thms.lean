module

public import Silmaril.Logic.Smt.NelsonOppen.Classic.Defs
import Silmaril.Proofs.Logic.Smt.NelsonOppen.Classic.Combination
import Silmaril.Proofs.Logic.Smt.NelsonOppen.Classic.EmptyTheory

public section

namespace Silmaril.Logic.Smt.NelsonOppen.Classic

open Silmaril.Logic.Institution.Examples
open StableInfinite (QuantifierFree StablyInfinite language)

/-- The classical nonemptiness sentence holds exactly when its sort has a value. -/
theorem holds_nonemptySentence_iff {Sg : FOL.Signature} (s : Sg.S) (M : FOL.Structure Sg) :
    (nonemptySentence s).Holds M ↔ Nonempty (M.carrier s) :=
  Proofs.Logic.Smt.NelsonOppen.Classic.holds_nonemptySentence_iff s M

/-- Requiring the nonemptiness sentence in a component theory amounts to requiring a
nonempty carrier of its sort. -/
theorem satisfies_nonemptyTheory_iff {S : Type} {L : Language S} {k : Nat} {Γ : Fin k → S}
    (s : S) (T : Set (FOL.Sentence L.toFOL)) (Φ : List (FOL.Formula L.toFOL Γ))
    (M : FOL.Structure L.toFOL) (ρ : ∀ i, M.carrier (Γ i)) :
    Satisfies (nonemptyTheory s T) Φ M ρ ↔ Nonempty (M.carrier s) ∧ Satisfies T Φ M ρ :=
  Proofs.Logic.Smt.NelsonOppen.Classic.satisfies_nonemptyTheory_iff s T Φ M ρ

/-- An arrangement adds only quantifier-free equalities and disequalities. -/
theorem quantifierFree_arrangement {Sg : FOL.Signature} {k : Nat} {Γ : Fin k → Sg.S}
    [DecidableEq Sg.S] (a : Arrangement Γ) :
    QuantifierFree (a.formula : FOL.Formula Sg Γ) :=
  Proofs.Logic.Smt.NelsonOppen.Classic.quantifierFree_arrangement a

/-- For countable single-sorted stably infinite theories, classical satisfiability of two
pure quantifier-free lists is equivalent to satisfiability of both components under a common
enumerated arrangement. The backward direction normalizes both component models to `ℕ`,
then uses the alignment of assignments realizing that arrangement. -/
theorem classicalCombinedSat_iff_arrangements
    {S : Type} [Subsingleton S] [DecidableEq S] {L R : Language S}
    [Countable (language L.toFOL).Symbols] [Countable (language R.toFOL).Symbols]
    {k : Nat} {Γ : Fin k → S} {s : S}
    {T : Set (FOL.Sentence L.toFOL)} {U : Set (FOL.Sentence R.toFOL)}
    {Φ : List (FOL.Formula L.toFOL Γ)} {Ψ : List (FOL.Formula R.toFOL Γ)}
    (left : StablyInfinite s T) (right : StablyInfinite s U)
    (qfLeft : ∀ φ ∈ Φ, QuantifierFree φ) (qfRight : ∀ φ ∈ Ψ, QuantifierFree φ) :
    ClassicalCombinedSat s T U Γ Φ Ψ ↔
      ∃ a ∈ Arrangement.enumerate Γ,
        ClassicalSideSat s T Γ (a.augment Φ) ∧ ClassicalSideSat s U Γ (a.augment Ψ) :=
  Proofs.Logic.Smt.NelsonOppen.Classic.classicalCombinedSat_iff_arrangements
    left right qfLeft qfRight

/-- The empty theory of any single-sorted signature is stably infinite. A carrier inclusion
into a larger structure preserves and reflects each quantifier-free formula on the old values. -/
theorem stablyInfinite_empty {Sg : FOL.Signature} [Subsingleton Sg.S] (s : Sg.S) :
    StablyInfinite s (∅ : Set (FOL.Sentence Sg)) :=
  Proofs.Logic.Smt.NelsonOppen.Classic.stablyInfinite_empty s

end Silmaril.Logic.Smt.NelsonOppen.Classic
