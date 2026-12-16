module

public import Silmaril.SSA.MixedDesignations.Model.Thms
public import Silmaril.SSA.MixedDerivations.Stage.Thms
public import Silmaril.SSA.MixedSafety.CellTest.Thms

public section
namespace Silmaril.Proofs.SSA.MixedDesignations
open Silmaril.SSA.MixedDesignations
open _root_.SSA SSA.Nom SSA.RAV SSA.Designated.Ref Silmaril.SSA.MixedSafety
open scoped ProdAlg

variable {𝔸 F : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F]
  {S : Sig} {B : S.BaseDes} (I : Interpretation 𝔸 B (State 𝔸 F))

/-- Restating even at the same algebra resets the policy. A unit
family asking for a cell would then be licensed despite having no
witness on the physical state. -/
theorem restate_not_visible (q : F) (l : 𝔸) :
    ¬ Silmaril.SSA.MixedDerivations.Observations (pack (I.restate (State 𝔸 F))) := by
  intro h
  let J := (Std.modelD16 𝔸).restate (State 𝔸 F)
  let P := (needsCell J).fam ()
  have hf : P.Functional := by
    rintro _ _ _ _ _ ⟨⟩ ⟨⟩ _ _ _ _
    rfl
  have hv : Visible P := h .unit P trivial hf
  have hc := (cell_reads J Heap.empty (FMap.single l (ACell.full q 1))).mpr
    (Finset.singleton_nonempty l)
  have he := (cell_reads J Heap.empty FMap.empty).mp (hv _ _ _ hc)
  exact Finset.not_nonempty_empty he

end Silmaril.Proofs.SSA.MixedDesignations
