module

public import Silmaril.SSA.Refinement.OpenLock.Correspondence.Thms
import Silmaril.Proofs.SSA.Refinement.OpenLock.Whole.Proper
import Silmaril.Proofs.SSA.Refinement.OpenLock.Whole.Shared
import Silmaril.Proofs.SSA.Refinement.OpenLock.Whole.Repartition
import Silmaril.Proofs.SSA.Refinement.OpenLock.Whole.Wait

/-! A stationary partner can distinguish deadlock tables even with one whole lock. -/

public section

namespace SSA.Refinement.OpenLock.Whole.Proofs

universe u

open Nom SepAlg Pool Observations
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Ret k)] {M : Machine A S W}
  {sem : F → Set (Part A W F)} {D : Finset A} {ℓ m t : A} {R : F}
  {cm : LCell F} {r : Tree (thrSigF A F S).R X}

private theorem dead_held {p g : Part A W F} {T : Tbl A W F}
    (held : T.lk.val m = some (R, .held)) :
    (sys M sem (Pool.Env.still X g)).Dead (D, Cfg.one T t (acquireN m r) p none, .unit) := by
  refine ⟨one_not_atBot, ?_⟩
  rintro _ (st | ⟨_, mv⟩)
  · obtain ⟨_, _, tab⟩ := step_free st
    simp [held] at tab
  · cases mv with
    | mk _ offer _ _ _ => exact offer

variable [Nominal A X]

theorem mixed_test (ne : ℓ ≠ m) (pr : Precise sem R) (pr' : Precise sem cm.fml)
    (ok : emp ∈ sem R) (k : cm.held = false) (lt : cm.q < 1) :
    let p := cell2 W ℓ (LCell.full false R) m cm
    let T := tbl2 (W := W) ℓ R m cm.fml
    let x := Cfg.one T ℓ (pair ℓ m r) p none
    let y := Cfg.one T ℓ (pair m ℓ r) p none
    ∃ B g, let E := Pool.Env.still X g
      D ⊆ B ∧ Start E B T ℓ p none .unit ∧ Fits sem x g ∧
      Pool.StuckAt M sem E B x .unit .unit ∧ Pool.StuckAt M sem E B y .unit .unit ∧
      ¬ PoolOrder M sem byTable E B x y .unit := by
  intro p T x y
  obtain ⟨cm', _, _, split⟩ := complement k lt true
  let g := cell W m cm'
  let E := Pool.Env.still X g
  obtain ⟨B, sub, hk⟩ := named (D := D ∪ supp g) (X := X) (ℓ := ℓ) (m := m) R cm.fml p g g
  have named' : Start E B T ℓ p none .unit :=
    ⟨Pool.Env.still_named (Finset.subset_union_right.trans sub), hk.id, hk.tbl, hk.part, hk.tok,
      fun _ _ => rfl⟩
  have j := join_cell_cell2 (W := W) ne (LCell.full false R) cm
  obtain ⟨_, jl, rest⟩ := join_assoc'
    (join_comm (join_cell_cell2 (W := W) ne (LCell.full false R) (LCell.full true cm.fml)))
    (Pool.join_cell split)
  rw [join_func jl (join_comm j)] at rest
  have fit : Fits sem x g :=
    ⟨_, repartition (fitsAt_two ne pr pr' ok _)
      (join_cell2 (cjoin_half_free R) (Cell.cjoin_comm (cjoin_half cm.fml))) rest⟩
  refine ⟨B, g, Finset.subset_union_left.trans sub, named', fit, ?_⟩
  have held : T.lk.val m = some (cm.fml, .held) := tbl2_lk_right ne _ _
  have deadY : (sys M sem E).Dead (B, y, .unit) := dead_held held
  obtain ⟨z, hz⟩ := fit
  obtain ⟨_, _, p', _, _, act⟩ := hz.acquire (FMap.val_single_self ..) rfl j (tbl2_lk_left ..)
  let U := T.lkIns ℓ (R, .held)
  let a := Cfg.one U ℓ (acquireN m r) p' none
  have step : Step M sem x g ℓ ∅ (supp (emp : Part A W F)) a := by
    have h := Step.acquire (M := M) (σ := x) (g := g) (FMap.val_single_self ..) act
    simpa only [x, a, Cfg.one, one_setThr, LCell.full_fml] using h
  let B' := B ∪ supp (emp : Part A W F) ∪ supp z.1
  have path : (sys M sem E).Reach (B, x, .unit) (B', a, .unit) :=
    Relation.ReflTransGen.single (.inl (EStep.mk hz step (Finset.disjoint_empty_left _)))
  have deadA : (sys M sem E).Dead (B', a, .unit) :=
    dead_held (R := cm.fml) (by simp [U, Tbl.lkIns, ne.symm, held])
  refine ⟨⟨_, _, path, Finset.singleton_ne_empty _, deadA⟩,
    ⟨_, _, .refl _, Finset.singleton_ne_empty _, deadY⟩, ?_⟩
  intro cmp
  let H := fun V : Tbl A W F => V.lk.val ℓ = some (R, .held)
  let P : Test A S W F X := fun σ disabled => disabled ∧ H σ.toTbl
  have passes : At M sem P E B x .unit .unit :=
    ⟨_, _, path, Finset.singleton_ne_empty _, deadA.1, deadA.2, FMap.val_insert_self ..⟩
  obtain ⟨_, _, path', _, _, _, obs⟩ := cmp.extra P ⟨H, rfl⟩ _ passes
  rcases Relation.ReflTransGen.cases_head path' with eq | ⟨_, tr, _⟩
  · have eq' := congrArg (fun v => v.2.1.toTbl) eq
    rw [← eq'] at obs
    simp [H, y, T, Cfg.one, tbl2_lk_left] at obs
  · exact deadY.2 _ tr

end SSA.Refinement.OpenLock.Whole.Proofs
