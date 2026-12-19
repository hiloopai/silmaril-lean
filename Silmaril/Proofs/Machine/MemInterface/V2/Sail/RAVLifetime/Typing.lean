module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Program
import Silmaril.SSA.KrishnaswamiRoTot.SC.Std.MetaAx.Thms

/-! Adapt the private-worker proof of LifetimeOwnership to Krishnaswami's designated
calculus. The second worker uses his current derivation unchanged. -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Proofs
open _root_.SSA Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Designated.SC.Std hiding eff
open Vff77e904.SC.Std (eff)
open V029ee33c.Ref
open SSA.Std (SEOpD16 numTD16 SBase)
open Nom SepAlg
open scoped Pointwise ProdAlg

theorem derived (μ : Mode) :
    CDerOn (specs Nat).lift (eff Nat) (ax Nat) (fun _ => CRule.NoEqEffectA1) (judgment μ) := by
  unfold judgment program effect
  refine CDerOn.conseq (by decide) μ (CDerOn.forkObs (fun _ h => h.1.1) μ
    (F := Designated.Ref.obsA (thr Nat) _ ⊤ ∅) (φ := Fx.one) (Φ := Assn.top)
    Assn.isPure_top (fun _ _ _ => trivial)
    (fun _ _ => thr_precise _) (fun _ _ => thr_noHeld _) ?_ ?_)
    (entails_of_eq (by rw [fml_emp_assn, emp_star]))
  · refine CDerOn.conseq (by decide) μ (P := (Designated.Ref.obsA (thr Nat) [] 0 ∅).star
      (BodyIn.emp.fml 0).assn) ?_ (fun _ _ h => h.1)
    unfold child
    refine CDerOn.conseq (by decide) μ (CDerOn.opL (by decide) μ (f := SEOpD16.alloc) _ .unit
      (F := Designated.Ref.obsA (thr Nat) [] 0 ∅) ?_)
      (entails_of_eq (by rw [fml_emp_assn, star_emp, alloc_preAt, liftA_emp, emp_star]))
    refine CDerOn.conseq (by decide) μ (CDerOn.opL (by decide) μ (f := SEOpD16.free) _ .unit
      (F := Designated.Ref.obsA (thr Nat) _ 0 ∅) ?_)
      (entails_frame (liftA _ (pt (.var .z) (numTD16 2))) (Designated.Ref.obsA _ _ 0 ∅)
        (liftA_mono (pt_entails_ptAny _ _))
        (by dsimp only [Tm.lg, Tm.ren, SSA.Std.numT_ren, Comp.incl, Ren.lift]; rw [alloc_postAt_num, obsA_wk])
        (by rw [free_preAt]; rfl))
    refine CDerOn.exit (fun _ h => h.1.1) μ .unit (Fx.le_refl _) ?_
    rw [free_postAt, liftA_emp, emp_star, assn_wk, fml_emp_assn]
    rw [wk_emp, star_emp, obsA_wk]
    exact fun _ _ h => h
  · refine CDerOn.conseq (by decide) μ (CDerOn.joinObs (fun _ h => h.1.1) μ (Q := (BodyIn.emp.fml 0).wk)
      (F := Assn.emp) (m := ⊤) (O := ∅)
      ⟨WithTop.coe_lt_top _, fun _ h => absurd h (Finset.notMem_empty _)⟩ ?_)
      (entails_of_eq (by rw [star_emp, obsA_wk]; exact star_comm _ _))
    have h := CDerOn.wk_reg (by decide) (fun _ => by decide)
      (fun _ _ => Vff77e904.Ref.CLaw.substClosed ax_substClosed)
      (V029ee33c.SC.Std.prog1_der (Ax := ax Nat) μ) (Ty.base (thr Nat).tid)
    refine CDerOn.conseq (by decide) μ h (entails_of_eq ?_)
    rw [star_emp, assn_wk, fml_emp_assn, obsA_wk, wk_emp, star_emp]

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Proofs
