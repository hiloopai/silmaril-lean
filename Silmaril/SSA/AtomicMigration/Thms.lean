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

/-- The revised rule admits every initial set, including the empty one. -/
theorem new_triple (s : Finset A) :
    Protocols.ATriple meaning family s (fun _ => {emp}) (allocate A)
      (fun _ _ => Set.univ) :=
  Proofs.new_triple s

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

/-- Reuse the old family and resource split for every fresh location and
timestamp. The continuation sees exactly the same known names. -/
theorem allocation {v : Val A} {K : XCont A (CMem A Fam) Fml A}
    (h : allocAtHolds599 semR app v D V p K) :
    Protocols.allocAtHolds semR app v D V p K :=
  Proofs.allocation h

/-- Safety at bed92cca implies safety at 1e57f9a6 at the same inputs
and with the same two knowledge-indexed posts. No restrictions on
thread nodes, iteration or the interpretation of formulas. -/
theorem safe {Q : RPostQ A (CMem A Fam) Fml X} {Sp : RPostS A (CMem A Fam) Fml}
    (h : ASafe599 semR app Q Sp D V c p) :
    Protocols.ASafe semR app Q Sp D V c p :=
  Proofs.safe h

/-- Use any historical triple on the same tree with the revised protocols. -/
theorem triple {P : VAssn A Fam Fml} {B : X → VAssn A Fam Fml}
    (h : ATriple semR app D P c B) : Protocols.ATriple semR app D P c B :=
  Proofs.triple h

end SSA.AtomicMigration
