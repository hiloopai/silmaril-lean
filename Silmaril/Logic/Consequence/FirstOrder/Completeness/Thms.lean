module

public import Silmaril.Logic.Consequence.FirstOrder.Derivation.Thms
import Silmaril.Proofs.Logic.Consequence.FirstOrder.Completeness.Signature
import Silmaril.Proofs.Logic.Consequence.FirstOrder.Completeness.Boundary

/-!
# Completeness of the first-order natural-deduction checker

For a signature with at least one constant, a finite sequent with any number of
free variables has a proof tree iff it holds in every nonempty structure.
There are no external proof-tree assumptions. The hypothesis on constants is
necessary for this particular checker on sentences. Its universal elimination
at scope zero requires an actual closed term.

The proof uses the signature maps of the checker to pass through a countable
language with fresh names. Henkin witnesses and a quotient of terms by proved
equality supply countermodels. There is no cardinality assumption on the signature.
-/

public section

namespace Silmaril.Consequence.FirstOrder.ND

open Silmaril.Logic.Institution.Examples.UFOL

variable {S : Signature} [∀ n, DecidableEq (S.Op n)] [∀ n, DecidableEq (S.Rel n)]

theorem complete [Nonempty (S.Op 0)] (j : Seq S) (h : ∀ M, j.ValidIn M) :
    (system S).derives [] j :=
  Proofs.Logic.Consequence.FirstOrder.Completeness.complete j h

theorem derives_iff_validIn [Nonempty (S.Op 0)] (j : Seq S) :
    (system S).derives [] j ↔ ∀ M, j.ValidIn M :=
  ⟨fun d M => DerivationSystem.derives_soundFor locallySound _ _ d M (fun _ h => nomatch h),
    complete j⟩

theorem countermodel [Nonempty (S.Op 0)] {j : Seq S} (hn : ¬ (system S).derives [] j) :
    ∃ M, ¬ j.ValidIn M :=
  not_forall.mp (mt (complete j) hn)

theorem treeDerives_eq_consequence [Nonempty (S.Op 0)] : treeDerives S = consequence S := by
  refine le_antisymm treeDerives_le_consequence (fun g p h => complete ⟨0, g, p⟩ ?_)
  intro M ρ
  exact (show Fin.elim0 = ρ from Subsingleton.elim _ _) ▸ h M

theorem cannot_instantiate [IsEmpty (S.Op 0)] : ¬ treeDerives S [] (.not (.all (.not .tt))) :=
  Proofs.Logic.Consequence.FirstOrder.Completeness.cannot_instantiate

theorem treeDerives_eq_consequence_iff : treeDerives S = consequence S ↔ Nonempty (S.Op 0) :=
  ⟨Proofs.Logic.Consequence.FirstOrder.Completeness.has_constant,
    fun h => @treeDerives_eq_consequence S _ _ h⟩

end Silmaril.Consequence.FirstOrder.ND
