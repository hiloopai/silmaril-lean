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

/-- In every fitting observer environment, the pool shows exactly the
observations of an immediate unit return. -/
theorem observations (hl : l ∈ D) :
    Pool.EquivSRev (Std.modelD16 A).Mt sem (fun _ => ∅) D
      (exampleTree l) (Tree.ret .unit) (part l 0) :=
  Proofs.observations hl

/-- In particular the proposed unit-level read-only predicate holds. -/
theorem read_only (hl : l ∈ D) :
    Pool.RoU (Std.modelD16 A).Mt sem (fun _ => ∅) D (exampleTree l) (part l 0) :=
  Or.inl ⟨.unit, observations hl⟩

/-- Even if safety can choose the fork formula anew after erasure,
every sound post has to admit both contents. -/
theorem necessary {P : Set (Part A (Heap A) A)} {tot : Prop}
    {lvl : A → ℕ} {m : WithTop ℕ} {O : Finset ℕ}
    (hs : (Std.modelD16 A).Mt.SafeT tot sem lvl (fun _ _ => {x | x.2 ∈ P})
      (fun _ _ => ∅) D (Tree.forget (exampleTree l)) (part l 0) m O) :
    sem l ⊆ P :=
  Proofs.necessary hs

/-- Exact partial safety after erasure, even though the child, the
observer and the read expose no change to the initial cell. -/
theorem safe_iff {P : Set (Part A (Heap A) A)} (hl : l ∈ D)
    (lvl : A → ℕ) (m : WithTop ℕ) (O : Finset ℕ) :
    (Std.modelD16 A).Mt.SafeT False sem lvl (fun _ _ => {x | x.2 ∈ P})
      (fun _ _ => ∅) D (Tree.forget (exampleTree l)) (part l 0) m O ↔ sem l ⊆ P :=
  Proofs.safe_iff hl lvl m O

/-- N5. Requiring the initial cell at the exit fails even if the proof
can choose its transfer formula. Allow any mode, levels and obligations. -/
theorem not_invariant {tot : Prop} {lvl : A → ℕ} {m : WithTop ℕ} {O : Finset ℕ} :
    ¬ (Std.modelD16 A).Mt.SafeT tot sem lvl
      (fun _ _ => {x | x.2 ∈ sem l ∧ x.2 = part l 0})
      (fun _ _ => ∅) D (Tree.forget (exampleTree l)) (part l 0) m O :=
  Proofs.not_invariant

/-- The strengthened annotated safety clause fails too. -/
theorem not_annotated :
    ¬ (Std.modelD16 A).Mt.SafeDRev sem (fun _ => {x | x.2 ∈ sem l ∧ x.2 = part l 0})
      (fun _ => ∅) D (exampleTree l) (part l 0) :=
  Proofs.not_annotated

end SSA.JoinInvariant
