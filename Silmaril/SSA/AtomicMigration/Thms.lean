module

public import Silmaril.SSA.AtomicMigration.Defs
import Silmaril.Proofs.SSA.AtomicMigration

/-! Comparing atomic allocation before and after Neel Krishnaswami's
change of the knowledge clause in *ssa-v2*, concurrent/ra/cas.md §3.4. -/

public section
namespace SSA.AtomicMigration

open Nom SepAlg RAV Atomic
open scoped Pointwise ProdAlg
variable {A : Type} [DecidableEq A] [Infinite A]

/-- The resource interpretation respects renaming, including of views. -/
theorem meaning_smul (π : FinPerm A) {a : A} {V : RA.View A} {p : APart A A A}
    (h : p ∈ meaning a V) : π • p ∈ meaning (π • a) (π • V) :=
  Proofs.meaning_smul π h

/-- Under the old clause, even the permissive triple needs at least one
known name. The tree, its input and both posts can be name-free. -/
theorem old_triple_iff (s : Finset A) :
    ATriple meaning family s (fun _ => {emp}) (allocate A) (fun _ _ => Set.univ) ↔
      s.Nonempty :=
  Proofs.old_triple_iff s

/-- The same obstruction is present at the single input with empty
resources and zero view. -/
theorem old_safe_iff (D : Finset A) :
    ASafe599 meaning family (fun _ => Set.univ) (fun _ => ∅)
      D RA.View.zero (allocate A) emp ↔ D.Nonempty :=
  Proofs.old_safe_iff D

end SSA.AtomicMigration
