module

public import Silmaril.Logic.Smt.NelsonOppen.Search.Countable.Defs
public import Silmaril.Logic.Smt.NelsonOppen.Search.Thms
public import Silmaril.Logic.Smt.NelsonOppen.StableInfinite.Thms
import Silmaril.Logic.Smt.NelsonOppen.Search.Countable.Proofs

@[expose] public section

/-! # Classical single-sorted Nelson–Oppen combination -/

namespace Silmaril.Logic.Smt.NelsonOppen

open Silmaril.Logic.Institution.Examples

/-- The explicit nonemptiness axiom enforces the classical carrier convention. -/
theorem holds_inhabitedSentence {Sg : FOL.Signature} (M : FOL.Structure Sg) (s : Sg.S) :
    (inhabitedSentence s).Holds M ↔ Nonempty (M.carrier s) :=
  CountableProofs.holds_inhabitedSentence M s

/-- For two countable single-sorted signatures with stably infinite theories, a quantifier-free
problem has a combined classical model iff some arrangement is classically satisfiable on
both sides. Downward Löwenheim–Skolem supplies models on `Nat` in the reverse direction.
The nonemptiness axiom matters also when the shared context is empty. -/
theorem combinedSat_iff_arrangements_of_stablyInfinite
    {S : Type} [DecidableEq S] [Subsingleton S] (s : S) {L R : Language S}
    [Countable (StableInfinite.language L.toFOL).Symbols]
    [Countable (StableInfinite.language R.toFOL).Symbols]
    {k : Nat} {Γ : Fin k → S}
    {T : Set (FOL.Sentence L.toFOL)} {U : Set (FOL.Sentence R.toFOL)}
    {Φ : List (FOL.Formula L.toFOL Γ)} {Ψ : List (FOL.Formula R.toFOL Γ)}
    (left : StableInfinite.StablyInfinite (Sg := L.toFOL) s T)
    (right : StableInfinite.StablyInfinite (Sg := R.toFOL) s U)
    (hΦ : ∀ φ ∈ Φ, StableInfinite.QuantifierFree φ)
    (hΨ : ∀ ψ ∈ Ψ, StableInfinite.QuantifierFree ψ) :
    CombinedSat (withInhabitedSort s T) (withInhabitedSort s U) Γ Φ Ψ ↔
      ∃ a ∈ Arrangement.enumerate Γ,
        SideSat (withInhabitedSort s T) Γ (a.augment Φ) ∧
        SideSat (withInhabitedSort s U) Γ (a.augment Ψ) :=
  let _ : Subsingleton L.toFOL.S := ‹Subsingleton S›
  let _ : Subsingleton R.toFOL.S := ‹Subsingleton S›
  ⟨exists_arrangement_of_combinedSat, fun ⟨a, _, hL, hR⟩ => combinedSat_of_satOn_arrangement a
    (CountableProofs.satOn_nat (StableInfinite.natModelProperty_of_stablyInfinite left)
      (CountableProofs.augmented_quantifierFree a hΦ) hL)
    (CountableProofs.satOn_nat (StableInfinite.natModelProperty_of_stablyInfinite right)
      (CountableProofs.augmented_quantifierFree a hΨ) hR)⟩

end Silmaril.Logic.Smt.NelsonOppen
