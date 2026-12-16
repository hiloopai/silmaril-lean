module

public import Silmaril.SSA.Refinement.OpenLock.Correspondence.Thms
import Silmaril.Proofs.SSA.Refinement.OpenLock.Whole.Repartition

/-! Krishnaswami's stationary partner can hold the complement of any proper share. -/

public section

namespace SSA.Refinement.OpenLock.Whole.Proofs

universe u

open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} {sem : F → Set (Part A W F)} {D : Finset A} {ℓ m : A}
  {cl cm : LCell F}

/-- The complementary share can hold the lock or leave it free. -/
theorem complement (l : cl.held = false) (lt : cl.q < 1) (h : Bool) :
    ∃ c, c.held = h ∧ c.fml = cl.fml ∧ Cell.cjoin cl c (LCell.full h cl.fml) := by
  refine ⟨⟨1 - cl.q, h, cl.fml, sub_pos.mpr lt, sub_le_self _ cl.pos.le⟩, rfl, rfl, ?_⟩
  simp [LCell.cjoin_iff, l]

variable [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {r : Tree (thrSigF A F S).R X} {x : X}

theorem proper_one (pr : Precise sem cl.fml) (l : cl.held = false) (lt : cl.q < 1) :
    ¬ ShowsStuckS M sem (fun _ => ∅) D (acquireN ℓ r) (Tree.ret x) (cell W ℓ cl) := by
  intro le
  obtain ⟨k, _, same, split⟩ := complement l lt true
  let g := cell W ℓ k
  let p := cell W ℓ cl
  let E := Pool.Env.still X g
  let T := heldTbl (W := W) ℓ cl.fml
  let B := insert ℓ (D ∪ supp cl.fml)
  have hit : ℓ ∈ B := Finset.mem_insert_self ..
  have sub : D ⊆ B := Finset.subset_union_left.trans (Finset.subset_insert ..)
  have names : supp cl.fml ⊆ B := Finset.subset_union_right.trans (Finset.subset_insert ..)
  have named : Start E B T ℓ p none .unit :=
    ⟨Pool.Env.still_named (supp_subset (supports_cell hit (same.symm ▸ names))), hit,
      (start_held (W := W) (X := X) hit hit names).tbl, supp_subset (supports_cell hit names),
      fun _ h => (nomatch h), fun _ _ => rfl⟩
  have fit (c : Tree (thrSigF A F S).R X) : Fits sem (Cfg.one T ℓ c p none) g :=
    ⟨_, repartition (fitsAt_held pr c) (join_comm (Pool.join_cell (cjoin_half cl.fml)))
      (Pool.join_cell split)⟩
  have hs : Pool.StuckAt M sem E B (Cfg.one T ℓ (acquireN ℓ r) p none) .unit .unit :=
    stuckAt_acquire_held (FMap.val_single_self ..) (fun _ _ _ _ _ h => h)
  exact not_stuckAt_ret (fit _) (le E B _ _ _ _ sub named (fun _ => rfl) (fit _) _ hs)

end SSA.Refinement.OpenLock.Whole.Proofs
