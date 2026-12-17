module

import Silmaril.SSA.KrishnaswamiPEKnown.Thms
import Silmaril.SSA.KrishnaswamiTokNamed.Std.TokNamed.Thms
import Silmaril.SSA.KrishnaswamiDesignations.Conc.Mach.Thms

/-! Independent clients of Neel Krishnaswami’s partial equivariance results at eacde6ef.
See `docs/ssa/ssa-v2/krishnaswami-pe-known.md` and `NOTICES/KrishnaswamiSSA`. -/

namespace SSA.Veacde6ef.SC.Pool.Examples

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.Vc314fd3e.SC.Pool
open scoped Pointwise ProdAlg

noncomputable section

private abbrev M := (Designated.SC.Std.model ℕ).Mt

/-- All nine model hypotheses hold for the standard SC machine with heap domains as ownership. -/
theorem heapHyp : PEHyp M Std.Fml.sem Heap.dom where
  w1 := Heap.w1
  loc := Designated.Ref.Model.mt_localAct Std.localActD16 Heap.w1
  pers := Designated.Ref.Model.mt_persAct Std.localActD16 Heap.w1
  equiv := Designated.Ref.Model.mt_equivariant Std.equivariantD16
  noInv := Designated.Ref.Model.mt_noInvent Std.noInventD16 Heap.w1
  semEq π φ p hp := Std.Body.sem_smul π φ.body p hp
  valSwap := Std.heap_valSwap
  ownApart _ _ _ h := h.1
  ownSupp := Heap.dom_subset_supp

/-- The original obligation fails even on the standard heap. -/
theorem heapFails {X : Type} [Nominal ℕ X] : ¬ PEOk (X := X) M Std.Fml.sem Heap.dom :=
  peOk_false heapHyp

/-- The repair, if proved, gives the receipt consequence for every stop specification. -/
theorem heapReceipt {X : Type} [Nominal ℕ X] (repair : PEOkKn (X := X) M Std.Fml.sem Heap.dom)
    (Sp : Finset ℕ → Set (Part ℕ (Heap ℕ) (Std.Fml ℕ))) :
    GivenTakenOk (X := X) M Std.Fml.sem Sp Heap.dom :=
  givenTakenOk_of repair

end
end SSA.Veacde6ef.SC.Pool.Examples
