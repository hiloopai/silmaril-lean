module

public import Silmaril.SSA.Refinement.RunValidityBridge.Thms
public import Silmaril.SSA.Refinement.RunValidity.Examples
import Silmaril.Proofs.SSA.Refinement.RunValidityBridge.Examples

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

open Nom Pool SepAlg
local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "Peer" => Pool.Env.still PUnit (emp : Resources A)

/-- H2 can fail with a fixed return post if the stop post shrinks.
The detached thread owns a cell and has a token permitting the deposit. -/
theorem shrinking_stop (l t : A) :
    let p := part l (.num 0)
    let o := some (occupied l)
    let D := insert t (supp p ∪ supp (occupied l))
    let Sp := fun K : Finset A => {r | r = p ∧ K.card ≤ D.card}
    let c : Code A := stopN (fun _ => ⊥)
    Start Peer D Tbl.nil t p o .unit ∧ StopOk Std.Fml.sem Sp o ∧
    Fits Std.Fml.sem (Cfg.one Tbl.nil t c p o) emp ∧
    (M).SafeDRev Std.Fml.sem (fun _ => ∅) Sp D c p ∧
    ¬ SC.Pool.ValidRuns M Std.Fml.sem (fun _ => ∅) Sp D c p ∧
    ¬ RunValidity.ValidRuns M Std.Fml.sem (fun _ => ∅) Sp D c p :=
  Proofs.shrinking_stop l t

end SSA.Refinement.RunValidity.Bridge
