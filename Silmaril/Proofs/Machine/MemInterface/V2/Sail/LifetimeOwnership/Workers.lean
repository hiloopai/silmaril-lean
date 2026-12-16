module

public import Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Workers.Defs
import Silmaril.SSA.Krishnaswami.Conc.MetaRen.Thms
import Silmaril.SSA.Krishnaswami.Std.MetaAx.Thms

/-! Compose a private worker with Neel Krishnaswami's `prog1_der` by weakening. -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Workers.Proofs

open _root_.SSA Ref Std SepAlg Nom
open scoped Pointwise ProdAlg
noncomputable section

theorem derived (μ : Mode) :
    CDerOn (specs Nat) (eff Nat) (ax Nat) CRule.NoEqEffect (.reg μ
      (.arr (Ty.base SBase.val) ((Ref.obsA (thr Nat) _ ⊤ ∅).star post1) Fx.one)
      program (Ref.obsA (thr Nat) [] ⊤ ∅) effect) := by
  unfold program effect
  refine CDerOn.conseq (by decide) μ (CDerOn.forkObs (fun _ h => h) μ
    (F := Ref.obsA (thr Nat) _ ⊤ ∅) (φ := Fx.one)
    (fun _ => thr_precise _) (fun _ => thr_noHeld _) ?_ ?_)
    (entails_of_eq (by rw [fml_emp_assn, emp_star]))
  · unfold child
    refine CDerOn.conseq (by decide) μ (CDerOn.op (by decide) μ (f := SEOp.alloc) (numT 2) .unit
      (F := Ref.obsA (thr Nat) [] 0 ∅) ?_)
      (entails_of_eq (by rw [fml_emp_assn, star_emp, alloc_preAt, liftA_emp, emp_star]; rfl))
    refine CDerOn.conseq (by decide) μ (CDerOn.op (by decide) μ (f := SEOp.free) (.var .z) .unit
      (F := Ref.obsA (thr Nat) _ 0 ∅) ?_)
      (entails_frame (liftA _ (pt (.var .z) (numT 2))) (Ref.obsA _ _ 0 ∅)
        (liftA_mono (pt_entails_ptAny _ _)) (by rw [alloc_postAt_num, obsA_wk]) (by rw [free_preAt]))
    refine CDerOn.exit (fun _ h => h) μ .unit (Fx.le_refl _) ?_
    rw [free_postAt, liftA_emp, emp_star, assn_wk, fml_emp_assn]
    rw [wk_emp, star_emp, obsA_wk]
    exact fun _ _ h => h
  · refine CDerOn.conseq (by decide) μ (CDerOn.joinObs (fun _ h => h) μ (Q := (BodyIn.emp.fml 0).wk)
      (F := Assn.emp) (m := ⊤) (O := ∅)
      ⟨WithTop.coe_lt_top _, fun _ h => absurd h (Finset.notMem_empty _)⟩ ?_)
      (entails_of_eq (by rw [star_emp, obsA_wk]; exact star_comm _ _))
    have h := CDerOn.wk_reg (by decide) (fun _ => by decide)
      (fun _ => CLaw.substClosed ax_substClosed) (prog1_der (Ax := ax Nat) μ) (Ty.base (thr Nat).tid)
    refine CDerOn.conseq (by decide) μ h (entails_of_eq ?_)
    rw [star_emp, assn_wk, fml_emp_assn, obsA_wk, wk_emp, star_emp]

theorem certified (g : Heap Nat) : RAModelBridge.Certified 0 (initial g) := by
  let s : Silmaril.SSA.SeparationInstitution.ReleaseAcquire.Start Nat :=
    ⟨0, RAModelBridge.Memory.initial g, g⟩
  exact RangeOwnership.typed_region (s := s) (h := emp) (derived .part).toCDer ⟨rfl, rfl⟩
    ⟨by rw [Std.supp_punit]; exact Finset.empty_subset _, RAModelBridge.initial_wf _,
      join_comm (join_emp _), RAModelBridge.initial_visible⟩

end
end Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Workers.Proofs
