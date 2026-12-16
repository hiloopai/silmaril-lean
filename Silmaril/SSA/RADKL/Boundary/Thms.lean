module

public import Silmaril.SSA.RADKL.Boundary.Defs
import Silmaril.Proofs.SSA.RADKL.Update
import Silmaril.Proofs.SSA.RADKL.Dilute

/-! Sharp limits of the read-only comparison. -/

@[expose] public section

namespace SSA.RADKL

open Nom

/-- On a represented (downward) state, introducing an unused read before
a pure return satisfies the pinned order exactly when the reader is current
at that location. No global currency assumption is needed. -/
theorem discard_iff {n : ℕ} {V X : Type} [Nominal ℕ V] [Nominal ℕ X] [Finite V]
    {μ : Mem n V} {a : View n} {c : Tick n} {h : RA.WStore ℕ V}
    (rep : Represents c μ a h) (i : Fin n) (x : X) :
    (raW ℕ V).RefAt (lower (.ask i fun _ => .ret x)) (lower (Code.ret (n := n) x)) h ↔
      ∀ m ∈ μ, m.loc = i → m.time ≤ a i := Proofs.discard_iff rep i x

namespace Boundary

theorem valid_initial : ValidMem initial := Proofs.valid_initial

theorem valid_pair (g : ℚ) (lo : 0 ≤ g) (hi : g < 2) : ValidMem (pair g) :=
  Proofs.valid_pair g lo hi

/-- Equal DKL denotations can violate both pinned orders on the same part. -/
theorem separation :
    Included discard skip ∧ Included skip discard ∧
    ∃ h ∈ compatible 1 Bool, ¬ (raW ℕ Bool).RefAt (lower discard) (lower skip) h ∧
      ¬ (raW ℕ Bool).RefAlong (lower discard) (lower skip) h := Proofs.separation

/-- Counterexample to the converse of `refines_included`. -/
theorem strict :
    Included discard skip ∧ ¬ (raW ℕ Bool).Refines (lower discard) (lower skip) (compatible 1 Bool) :=
  Proofs.strict

/-- Even inclusion of the abstract traces fails to imply pinned refinement. -/
theorem abstract_strict :
    Refines discard skip ∧ ¬ (raW ℕ Bool).Refines (lower discard) (lower skip) (compatible 1 Bool) :=
  ⟨abstract_iff_concrete.mpr strict.1, strict.2⟩

/-- Pure return can have a local publication after abstract closure. -/
theorem dilute_return : Abstract skip diluted false ∧ diluted.Active := Proofs.dilute_return

/-- All frames of one initial part do not suffice. A DKL interruption
can publish a new value in the very history the pinned part owns. -/
theorem interruption :
    (∃ h, Represents (rank initial) initial old.view h ∧
      (raW ℕ Bool).Refines (lower inspect) (lower skip) {h}) ∧
    denote inspect old.view [initial, pair 0] (recent 0).view true ∧
    ¬ denote skip old.view [initial, pair 0] (recent 0).view true := Proofs.interruption

/-- Two DKL memories give the same packed state. Only one allows a
successful operational CAS. The pinned CAS cannot succeed in that state. -/
theorem interval_boundary :
    CanUpdate (pair 1) ∧ ¬ CanUpdate (pair 0) ∧
    ∃ h, Represents (rank (pair 1)) (pair 1) old.view h ∧
      Represents (rank (pair 1)) (pair 0) old.view h ∧
      ¬ ∃ B l, (raW ℕ Bool).Exits probe h B true l := Proofs.interval_boundary

end Boundary
end SSA.RADKL
