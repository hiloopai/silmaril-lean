module

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RangeOwnership.Copy.Loop

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Copy.Proofs

open _root_.SSA _root_.SSA.Std _root_.SSA.Ref _root_.SSA.Nom _root_.SSA.SepAlg
open Silmaril.X86.MemoryModel.Tso (Byte)
open scoped ProdAlg
noncomputable section

variable {Γ : Ctx sig} {l : Vars Γ} {j : Job} {n : Nat}

/- Use the pinned fork and join rules at child level zero. The parent's
write follows the derivation pattern of the Adjacent client. -/

theorem derived (μ : Mode) (l : Vars Γ) (j : Job) (n : Nat) :
    CDerOn (specs Nat) (eff Nat) (ax Nat) CRule.NoEqEffect
      (.reg μ (.arr .unit (post l j n) Fx.one) (program l j n) (pre l j n) (effect n)) := by
  unfold program pre effect
  let q := ranges l j (copied j) n
  refine CDerOn.forkObs (φ := Fx.one) (fun _ h => h) μ
    (fun _ => thr_precise _) (fun _ => thr_noHeld _) ?_ ?_
  · rw [star_comm (Ref.obsA (thr Nat) Γ _ _)]
    refine loop_der μ l j n _ _ ?_
    rw [assn_wk, ← obsA_wk, ← wk_star, star_comm]
    exact fun _ _ h => h
  refine CDerOn.conseq (by decide) μ (CDerOn.op (by decide) μ (f := SEOp.write)
    (.pair (.var (l j.peer).s) (numT j.put.toNat)) .unit
    (F := (handle (.var .z) q.wk).star (Ref.obsA (thr Nat) _ ⊤ ∅)) ?_)
    (entails_frame (liftA _ (pt (.var (l j.peer).s) (numT (j.before j.peer).toNat))) _
      (liftA_mono (pt_entails_ptAny _ _))
      (by rw [wk_star, wk_cell, cellF_assn, obsA_wk]; exact star_left_comm _ _ _) (by rw [write_preAt]))
  refine CDerOn.conseq (by decide) μ (CDerOn.joinObs (fun _ h => h) μ (Q := q.wk.wk)
    (F := (cellF (l j.peer).s.s j.put.toNat).assn) (m := ⊤) (O := ∅)
    ⟨WithTop.coe_lt_top _, fun _ h => absurd h (Finset.notMem_empty _)⟩ ?_)
    (entails_of_eq (by
      rw [write_postAt, pt_wk_num, wk_star, obsA_wk, handle_wk, cellF_assn]
      rw [star_comm, star_comm (handle _ _)]))
  refine CDerOn.exit (fun _ h => h) μ .unit (Fx.le_refl _) ?_
  rw [assn_wk, assn_wk, ← wk_cell, ← wk_cell]
  exact fun _ _ h => h

end
end Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Copy.Proofs
