module

public import Silmaril.SSA.Refinement.OpenLock.Correspondence.Thms
import Silmaril.Proofs.SSA.Refinement.OpenLock.Whole.Proper
import Silmaril.Proofs.SSA.Refinement.OpenLock.Whole.Repartition
import Silmaril.Proofs.SSA.Refinement.OpenLock.Whole.Rival

/-! Krishnaswami's two-lock test with arbitrary proper shares and distinct formulas. -/

public section

namespace SSA.Refinement.OpenLock.Whole.Proofs

universe u

open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} {sem : F → Set (Part A W F)} {D : Finset A} {ℓ m : A}
  {cl cm : LCell F} [Nominal A X]

private theorem named (R R' : F) (p g g' : Part A W F) :
    ∃ B, D ⊆ B ∧ Start (Pool.Env.acq X ℓ g g') B (tbl2 ℓ R m R') ℓ p none ⟨false⟩ := by
  let B := insert ℓ (insert m (D ∪ supp R ∪ supp R' ∪ supp p ∪ supp g ∪ supp g'))
  have l : ℓ ∈ B := by simp [B]
  have k : m ∈ B := by simp [B]
  have hR : supp R ⊆ B := fun _ h => by simp [B, h]
  have hR' : supp R' ⊆ B := fun _ h => by simp [B, h]
  refine ⟨B, fun _ h => by simp [B, h], Pool.Env.acq_named l
    (fun _ h => by simp [B, h]) (fun _ h => by simp [B, h]), l, ?_,
    fun _ h => by simp [B, h], fun _ h => (nomatch h), fun _ _ => rfl⟩
  refine Tbl.supports_iff.mpr ⟨FMap.supports_insert (FMap.supports_single k ?_) l ?_, FMap.supports_empty⟩
  · exact supports_pair (supports_iff_supp.mpr hR') (fun _ _ => rfl)
  · exact supports_pair (supports_iff_supp.mpr hR) (fun π _ => congrArg LockE.free (NomSepAlg.smul_emp π))

variable [∀ k, Nominal A (S.Ret k)] {M : Machine A S W} {r : Tree (thrSigF A F S).R X}

theorem proper_pair (ne : ℓ ≠ m) (pr : Precise sem cl.fml) (pr' : Precise sem cm.fml)
    (ok : emp ∈ sem cl.fml) (l : cl.held = false) (k : cm.held = false)
    (lt : cl.q < 1) (lt' : cm.q < 1) :
    ¬ ShowsStuckS M sem (fun _ => ∅) D (pair ℓ m r) (pair m ℓ r) (cell2 W ℓ cl m cm) := by
  intro le
  obtain ⟨x, hx, same, sx⟩ := complement l lt false
  obtain ⟨y, _, _, sy⟩ := complement k lt' true
  let p := cell2 W ℓ cl m cm
  let g := cell2 W ℓ x m y
  let g' := cell2 W ℓ (x.setHeld true) m y
  let T := tbl2 (W := W) ℓ cl.fml m cm.fml
  obtain ⟨B, sub, start⟩ := named (D := D) (X := X) (ℓ := ℓ) (m := m) cl.fml cm.fml p g g'
  have fit : Fits sem (Cfg.one T ℓ (pair ℓ m r) p none) g :=
    ⟨_, repartition (fitsAt_two ne pr pr' ok _)
      (join_cell2 (cjoin_half_free cl.fml) (Cell.cjoin_comm (cjoin_half cm.fml)))
      (join_cell2 sx sy)⟩
  have act : TAct sem T g (.acquire ℓ emp) (T.lkIns ℓ (x.fml, .held)) g' :=
    .acquire ℓ x emp hx (join_cell_cell2 ne x y) (by rw [same]; exact tbl2_lk_left ..)
      (join_cell_cell2 ne _ _) (join_emp _)
  obtain ⟨yes, no, _⟩ := rival_test (M := M) (D := B) ne l (join_cell_cell2 ne cl cm)
    (tbl2_lk_right ne cl.fml cm.fml) act fit
  exact no (le _ B _ _ _ _ sub start (fun _ => rfl) fit _ yes)

end SSA.Refinement.OpenLock.Whole.Proofs
