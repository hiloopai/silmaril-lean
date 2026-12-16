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

/-- Only the revised allocation clause satisfies the name-forgetting law
in this equivariant, precise model. -/
theorem forget_differs :
    (Protocols.allocAtCl (meaning (A := A)) family).Forget ∧
      ¬ (allocAtCl599 (meaning (A := A)) family).Forget :=
  Proofs.forget_differs

variable {Fam Fml X : Type} [Nominal A Fam] [Nominal A Fml] [Nominal A X]
  {semR : RSem A (CMem A Fam) Fml} {app : Fam → Val A → Fml}
  {D : Finset A} {V : RA.View A} {p : APart A Fam Fml}
  {c : Tree (thrSigF A Fml (Atomic.asig A)).R X}
  {s : Finset A} {P : VAssn A Fam Fml} {B : X → VAssn A Fam Fml}

/-- Use an old triple at one input, reserving only the names supporting
the current data, the code and the return assertion. The new proof
records that the returned part has known support. -/
theorem at_input
    (hsem : ∀ (π : FinPerm A) f u z, z ∈ semR f u → π • z ∈ semR (π • f) (π • u))
    (happ : ∀ (π : FinPerm A) q v, app (π • q) (π • v) = π • app q v)
    (h : ATriple semR app s P c B)
    (hb : Supports (↑D : Set A) (Atomic.retPost B ∅)) (hc : Supports (↑D : Set A) c)
    (hv : supp (𝔸 := A) V ⊆ D) (hp : supp p ⊆ D) (hP : p ∈ P V) :
    Protocols.ASafe semR app (namesPostR (Atomic.retPost B ∅)) (fun _ => ∅) D V c p :=
  Proofs.at_input hsem happ h hb hc hv hp hP

/-- Change the initial names of an old triple. No inclusion between
the two sets is needed. The precondition need only bound the names
of the owned part at each view. -/
theorem rebase
    (hsem : ∀ (π : FinPerm A) f u z, z ∈ semR f u → π • z ∈ semR (π • f) (π • u))
    (happ : ∀ (π : FinPerm A) q v, app (π • q) (π • v) = π • app q v)
    (h : ATriple semR app s P c B)
    (hb : Supports (↑D : Set A) (Atomic.retPost B ∅)) (hc : Supports (↑D : Set A) c)
    (hp : ∀ u z, z ∈ P u → supp z ⊆ D ∪ supp (𝔸 := A) u) :
    Protocols.ATriple semR app D P c B :=
  Proofs.rebase hsem happ h hb hc hp

/-- The revised rule admits every initial set, including the empty one. -/
theorem new_triple (s : Finset A) :
    Protocols.ATriple meaning family s (fun _ => {emp}) (allocate A)
      (fun _ _ => Set.univ) :=
  Proofs.new_triple s

end SSA.AtomicMigration
