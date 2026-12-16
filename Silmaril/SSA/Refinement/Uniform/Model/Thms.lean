module

public import Silmaril.SSA.Refinement.Uniform.Model.Defs
import Silmaril.Proofs.SSA.Refinement.Uniform.Local

/-!
# All SC machine obligations for the private history

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Refinement.Uniform

open Nom Pool SepAlg
open PoolTraces.Uniformity (Rank Ledger Credit permits extendsMap)
open scoped Pointwise ProdAlg PoolTraces.Uniformity

theorem w1 : NomSepAlg.W1 ℤ World := Proofs.w1

theorem equivSem (π : FinPerm ℤ) (k : Formula) (p : Share) (h : p ∈ sem k) :
    π • p ∈ sem (π • k) := Proofs.equivSem π k p h

theorem precise (k : Formula) : Precise sem k := Proofs.precise k

theorem equivariant : model.mach.Equivariant := Proofs.equivariant

theorem noInvent : model.mach.NoInvent := Proofs.noInvent

theorem localAct : ∀ a, model.mach.LocalAct a := Proofs.localAct

/-- I0, including the designated machine's typed ghost operations. -/
theorem progress (a : sig.Act) (w : World) : machine.step a w ≠ some ∅ :=
  Proofs.progress a w

@[reducible] noncomputable def thr : Designated.Ref.ThrModel model.toInterpretation threads where
  tidN := ⟨id, id, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  lckN := ⟨id, id, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  Fml := Formula
  sem := sem
  sem_smul := equivSem
  lvl _ := 0
  lvl_smul _ _ := rfl

end SSA.Refinement.Uniform
