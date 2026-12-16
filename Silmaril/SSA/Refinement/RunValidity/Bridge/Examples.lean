module

public import Silmaril.SSA.Refinement.RunValidity.Bridge.Thms
public import Silmaril.SSA.Refinement.RunValidity.Examples

/-! Neel Krishnaswami's standard allocator program and the N5
separation with his live stop predicate. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.RunValidity.Bridge

open Ref Outbox.N5
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {l : A} {D : Finset A}

/-- The standard allocation, fork, write, join, read and free typing
gives the source triple at all admissible entries. -/
theorem program :
    (livePart (Std.thrD16 A)).ValidReg (Examples.exits A) Std.prog19BA (obsAD16 (Std.thrD16 A) [] ⊤ ∅) :=
  region_iff.mpr Examples.program

/-- H4. At the fixed wide annotations, the source run predicate admits
the precise zero-cell exit and the annotated method rejects it. -/
theorem n5 (hl : l ∈ D) :
    SC.Pool.ValidRuns (Std.modelD16 A).Mt Std.Fml.sem (fun _ => {x | x.2 ∈ (zero l).sem})
      (fun _ => ∅) D (wide l) (part l (.num 0)) ∧
    ¬ (Std.modelD16 A).Mt.SafeDRev Std.Fml.sem (fun _ => {x | x.2 ∈ (zero l).sem})
      (fun _ => ∅) D (wide l) (part l (.num 0)) :=
  ⟨fixed_iff.mpr (Examples.n5 hl).1, (Examples.n5 hl).2⟩

end SSA.Refinement.RunValidity.Bridge
