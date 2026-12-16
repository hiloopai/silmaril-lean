module

public import Silmaril.SSA.JoinInvariant.Defs
import Silmaril.Proofs.SSA.JoinInvariant

/-! Pool observations versus the universal safety obligation at a join.
Silmaril proofs of Neel Krishnaswami's *ssa-v2* example N5. -/

public section
namespace SSA.JoinInvariant

open Nom SepAlg Machine
open scoped ProdAlg
variable {A : Type} [DecidableEq A] [Infinite A] {D : Finset A} {l : A}

/-- The restricted language respects permutations of addresses. -/
theorem equivariant (π : FinPerm A) (l : A) (p : Part A (Heap A) A) (hp : p ∈ sem l) :
    π • p ∈ sem (π • l) :=
  Proofs.equivariant π l p hp

/-- In a single whole heap, the cell at this address is unique. -/
theorem precise (l : A) : Precise sem l :=
  Proofs.precise l

/-- Annotated safety for any post accepting both possible transferred parts. -/
theorem safe {P : Set (Part A (Heap A) A)} (hl : l ∈ D) (hP : sem l ⊆ P) :
    (Std.modelD16 A).Mt.SafeDRev sem (fun _ => {x | x.2 ∈ P}) (fun _ => ∅)
      D (exampleTree l) (part l 0) :=
  Proofs.safe hl hP

end SSA.JoinInvariant
