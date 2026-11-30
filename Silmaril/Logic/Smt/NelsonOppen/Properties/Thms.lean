module

public import Silmaril.Logic.Smt.NelsonOppen.Properties.Defs
import Silmaril.Logic.Smt.NelsonOppen.Properties.Proofs.Combination

@[expose] public section

/-! # Cardinality and generalized Nelson–Oppen combination -/

namespace Silmaril.Logic.Smt.NelsonOppen.Properties

open Silmaril.Logic.Institution.Examples

variable {S : Type} {L R : Language S} {n : Nat} {Γ : Fin n → S}
  {T : Set (FOL.Sentence L.toFOL)} {U : Set (FOL.Sentence R.toFOL)}

open scoped Properties

/-- A carrier covered by finitely many variables is finite. -/
theorem finite_of_covers {A : S → Type} {ρ : ∀ i, A (Γ i)} (h : Covers ρ) (s : S) :
    Finite (A s) :=
  Proofs.finite_of_covers h s

/-- Strong finite witnessability implies ordinary finite witnessability for the same transform. -/
theorem StronglyFinitelyWitnessable.ordinary [DecidableEq S] {w : WitnessTransform L}
    (h : StronglyFinitelyWitnessable T w) : FinitelyWitnessable T w :=
  Proofs.ordinary_of_strong h

/-- A strongly polite theory is polite for the same witness transform. -/
theorem StronglyPolite.ordinary [DecidableEq S] {w : WitnessTransform L}
    (h : StronglyPolite T w) : Polite T w :=
  ⟨h.smooth, h.witnesses.ordinary⟩

/-- With a fixed arrangement, the strong witness yields a finite model whose carriers are
covered by the arrangement variables. Smoothness grows these carriers to match the other
model. The resulting aligned structures give a model of both queries and theories.
The proof applies when the arrangement adds variables beyond those from the witness. -/
theorem polite_transfer [DecidableEq S] {w : WitnessTransform L}
    (h : StronglyPolite T w) (q : Query L.toFOL Γ)
    {m : Nat} {Δ : Fin m → S} (f : ContextMap (extend Γ (w q).sorts) Δ)
    (hf : Function.Injective fun i => (f i).val) (r : Query R.toFOL Δ) (a : Arrangement Δ)
    (hLeft : SideSat T Δ [((w q).query.rename f).val, (Query.arrangement (L := L.toFOL) a).val])
    (hRight : SideSat U Δ [r.val, (Query.arrangement (L := R.toFOL) a).val]) :
    CombinedSat T U Δ [((w q).query.rename f).val] [r.val] :=
  Proofs.polite_transfer h q f hf r a hLeft hRight

/-- In the all-sorts-common variant, one strongly polite theory can be combined with an
arbitrary theory over the same sorts. A combined model supplies an existentially extended
assignment to both sides. Conversely, two witnesses for the same enumerated arrangement
combine, and restricting their glued assignment recovers the original queries. -/
theorem combinedSat_iff_polite [DecidableEq S] {w : WitnessTransform L}
    (h : StronglyPolite T w) (q : Query L.toFOL Γ) (r : Query R.toFOL Γ) :
    CombinedSat T U Γ [q.val] [r.val] ↔
      ∃ a ∈ Arrangement.enumerate (extend Γ (w q).sorts),
        SideSat T _ [(w q).query.val, (Query.arrangement (L := L.toFOL) a).val] ∧
        SideSat U _ [(r.rename (oldVars Γ (w q).sorts)).val,
          (Query.arrangement (L := R.toFOL) a).val] :=
  Proofs.polite_iff h q r

section SingleSort

variable {L R : Language Unit} {Γ : Fin n → Unit}
  {T : Set (FOL.Sentence L.toFOL)} {U : Set (FOL.Sentence R.toFOL)}

/-- Stable finiteness yields a semantic minimum on satisfying inputs by well-ordering.
An effective minimum-cardinality procedure is additional data. -/
theorem StablyFinite.exists_minimum (h : StablyFinite T) (q : Query L.toFOL Γ)
    (hs : SideSat T Γ [q.val]) : ∃ size, IsMinimum T q size :=
  Proofs.exists_minimum h q hs

/-- Under smoothness, realizable carrier sizes are exactly those at least as large as the
semantic minimum. The prescribed carrier can be infinite. -/
theorem IsMinimum.satOn_iff (h : Smooth T) {q : Query L.toFOL Γ} {size : Nat}
    (hmin : IsMinimum T q size) (C : Unit → Type) :
    SatOn C T Γ [q.val] ↔ Nonempty (Fin size ↪ C ()) :=
  Proofs.minimum_iff_satOn h q hmin C

/-- For a shiny side, an arrangement is compatible exactly when the local augmented query
is satisfiable and the other side realizes that arrangement on a carrier at least as large
as the local minimum. This criterion has a separate local satisfiability premise. -/
theorem combinedSat_iff_shiny (h : Shiny T) (q : Query L.toFOL Γ) (r : Query R.toFOL Γ) :
    CombinedSat T U Γ [q.val] [r.val] ↔
      ∃ a ∈ Arrangement.enumerate Γ,
        SideSat T Γ [(q.and (Query.arrangement (L := L.toFOL) a)).val] ∧
        SideSatAtLeast (h.minimum.size (q.and (Query.arrangement (L := L.toFOL) a))) U Γ
          [r.val, (Query.arrangement (L := R.toFOL) a).val] :=
  Proofs.shiny_iff h q r

end SingleSort

end Silmaril.Logic.Smt.NelsonOppen.Properties
