module

import Silmaril.SSA.RunEffects.CommonExit.Thms
import Silmaril.SSA.Refinement.DeterministicPools.Thms
import Silmaril.SSA.Refinement.RunOrder.ChildStops.Thms
import Silmaril.SSA.Krishnaswami.Std.HeapAlong.Thms
import Silmaril.SSA.Krishnaswami.Thread.PsiOp.Thms

/-!
# Different reads, one nominal exit

Independent Silmaril client (17 December 2026) on **Neel Krishnaswami**'s
standard heap in *ssa-v2*. See `NOTICES/KrishnaswamiSSA`.
-/

namespace SSA.CommonExitTest

open Nom Pool SSA.Std
open scoped Pointwise ProdAlg

private noncomputable abbrev read (l : ℕ) : Tree (asig ℕ).R (Val ℕ) :=
  Tree.op (⟨SEOp.read, l⟩ : (asig ℕ).Act)

private abbrev sem (_ : PUnit) : Set (Part ℕ (Heap ℕ) PUnit) := Set.univ

private theorem sem_smul (π : FinPerm ℕ) (φ : PUnit) (r : Part ℕ (Heap ℕ) PUnit) :
    r ∈ sem φ → π • r ∈ sem (π • φ) :=
  fun _ => Set.mem_univ _

private theorem read_spec {D : Finset ℕ} {p : Part ℕ (Heap ℕ) PUnit} {v : Val ℕ}
    {l : ℕ} (hl : l ∈ D) (cell : p.1.val l = some v) :
    Supports (↑D : Set ℕ) (read l) ∧ (mach ℕ).Det (read l) {p.1} ∧
      ValidRuns (mach ℕ) sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.thrF (read l)) p ∧
      (mach ℕ).ExitsTo (read l) p.1 (Res.mk ∅ (v, p.1)) := by
  have hb : Supports (↑D : Set ℕ) (read l) := by
    apply Tree.supports_op
    apply supports_iff_supp.mpr
    rw [ActSig.supp_act]
    change supp (𝔸 := ℕ) l ⊆ D
    rw [supp_name]
    exact Finset.singleton_subset_iff.mpr hl
  have hd : (mach ℕ).psiDet (Val ℕ) D (read l) p.1 := by
    apply Machine.psiDet_op (M := mach ℕ) (a := ⟨SEOp.read, l⟩)
    intro _ w hj
    refine ⟨Res.mk ∅ (v, w), ?_⟩
    rw [SSA.Std.step_read, Heap.join_val hj cell]
    rfl
  refine ⟨hb, hd, ?_, ?_⟩
  · apply (Refinement.RunOrder.childStops_iff Heap.w1 sem_smul (Tree.childStops_thrF _)).mpr
    exact Refinement.DeterministicPools.domain Heap.w1
      (Machine.Acts.mono (fun a _ => (localAct a).persAct) (Machine.acts_true _)) hb
      (Machine.psiDet_safe hd)
  · apply Machine.exitsTo_op_iff.mpr
    refine ⟨{Res.mk ∅ (v, p.1)}, ?_, Set.mem_singleton _⟩
    rw [SSA.Std.step_read, cell]
    rfl

-- Both cells point to 2. Only 0 and 1 are reserved by the caller.
example :
    let w := ((SepAlg.emp : Heap ℕ).set 0 (.name 2)).set 1 (.name 2)
    let p : Part ℕ (Heap ℕ) PUnit := (w, FMap.empty, FMap.empty, FMap.empty)
    LeRet (mach ℕ) sem {0, 1} (Tree.thrF (read 0)) (Tree.thrF (read 1)) p := by
  intro w p
  obtain ⟨hb, hd, hv, hx⟩ :=
    read_spec (D := {0, 1}) (p := p) (v := .name 2) (l := 0) (by simp) rfl
  obtain ⟨hb', hd', hv', hx'⟩ :=
    read_spec (D := {0, 1}) (p := p) (v := .name 2) (l := 1) (by simp) rfl
  exact LeRet.of_common_exit Heap.w1 (fun a => (localAct a).persAct)
    equivariant noInvent sem_smul (fun a _ e => Set.not_nonempty_empty (step_nonempty a e))
    hb hb' hd hd' hv hv' hx hx'

#print axioms SSA.Pool.EquivRet.of_common_exit
#print axioms SSA.Pool.LeRet.of_common_exit

end SSA.CommonExitTest
