module

public import Silmaril.SSA.Refinement.ClosedOutcomes.Examples.Defs
public import Silmaril.SSA.Refinement.ClosedOutcomes.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEqLaws.Thms
import Silmaril.Proofs.SSA.Refinement.ClosedOutcomes.Examples.Choice

/-!
**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §§4.4, 4.6,
revision `865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`.
Silmaril countermodels for the role of I0. See `NOTICES/KrishnaswamiSSA`.
-/

public section
noncomputable section

namespace SSA.Refinement.ClosedOutcomes.Examples

open Nom SepAlg Pool
open scoped ProdAlg Pointwise
open Observations.Examples (World sem)

attribute [local instance] tokens parts

variable {w w' : World} {B D : Finset ℕ} {b : Reply}

/-- Permuting names commutes with both actions. -/
theorem equivariant : machine.Equivariant :=
  Proofs.equivariant

/-- Neither action invents names. -/
theorem noInvent : machine.NoInvent :=
  Proofs.noInvent

/-- Both replies are possible and every reply preserves the whole state. -/
theorem choose_iff : machine.ActStep choose w B b w' ↔ B = ∅ ∧ w' = w :=
  Proofs.choose_iff

/-- The defined wait has no outcome even in a frame. -/
theorem wait_no : ¬ machine.ActStep wait w B b w' :=
  Proofs.wait_no

/-- Agreement beside arbitrary frames, including infinite marked interaction. -/
theorem agree (h : World) : machine.AgreeAlong branch zero h :=
  Proofs.agree h

/-- The first segments agree for every initially known set. -/
theorem segments (D : Finset ℕ) (h : World) :
    machine.AgreeNom D (Tree.cut (branch.thrF : Program)) (Tree.cut (zero.thrF : Program)) h :=
  Proofs.segments D h

/-- Typed equality with the exact post that returns zero and the empty resource. -/
theorem typed (D : Finset ℕ) :
    machine.TEqRev sem (fun _ => {(Val.num 0, emp)}) (fun _ => ∅) D branch.thrF zero.thrF emp :=
  Proofs.typed D

/-- The safety-based four-clause pool order agrees in both directions. -/
theorem four (D : Finset ℕ) : EquivRev machine sem D branch.thrF zero.thrF emp :=
  Proofs.four D

/-- The left choice reaches a disabled singleton. -/
theorem dead (hd : 0 ∈ D) : StuckAt machine sem idle D (initial branch.thrF) .unit .unit :=
  Proofs.dead hd

/-- Immediate return has no such run. -/
theorem zero_not_dead : ¬ StuckAt machine sem idle D (initial zero.thrF) .unit .unit :=
  Proofs.zero_not_dead

/-- The five-clause comparison fails even on the no-fault domain. -/
theorem not_le (s : Finset ℕ) : ¬ NoFault.LeS machine sem (fun _ => ∅) s branch.thrF zero.thrF emp :=
  Proofs.not_le s

/-- Both schedulers can exit with numeral zero and the original empty world. -/
theorem common_exit :
    let o : Res ℕ (Val ℕ × World) := Res.mk ∅ (Val.num 0, .absent)
    .exit o ∈ observed machine (branch.thrF : Program) .absent ∧
      .exit o ∈ observed machine (zero.thrF : Program) .absent :=
  Proofs.common_exit

/-- Only the choice can block in the closed scheduler. -/
theorem distinguishes :
    .deadlock ∈ observed machine (branch.thrF : Program) .absent ∧
      .deadlock ∉ observed machine (zero.thrF : Program) .absent :=
  Proofs.distinguishes

end SSA.Refinement.ClosedOutcomes.Examples
