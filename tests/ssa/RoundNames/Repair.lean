module

import Silmaril.SSA.RoundNames.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolClosed5.Thms

/-! The script holds only the outer key. Restore a known name in the inner
payload while leaving the other side, the outer entry and the key intact. -/

open SSA SSA.Nom SSA.Pool SSA.SepAlg
open SSA.Pool.RoundNames SSA.Pool.RoundNames.Nested
open scoped Pointwise ProdAlg

local instance : SepAlg (Resource Nat) := NomSepAlg.toSepAlg Nat

private abbrev r : Resource Nat := point 1 (.name 3)
private abbrev r' : Resource Nat := point 1 (.name 6)
private abbrev g : Resource Nat := key 5 (.inr (4, 1))
private noncomputable abbrev idle : Code Nat := Tree.ret PUnit.unit
private noncomputable abbrev σ := Cfg.one (table 1 3 4 5) 0 idle (emp : Resource Nat) none
private def names : Finset Nat := {0, 1, 3, 4, 5, 6}

-- Allocate both entries from the script side to establish fit without assumptions.
private theorem fit : Fits meaning σ g := by
  let start := Cfg.one Tbl.nil 0 idle (emp : Resource Nat) none
  have init : Fits meaning start r := ⟨_, fitsAt_closed (join_comm (join_emp _))⟩
  let Q : Formula Nat := .inl 1
  let R : Formula Nat := .inr (4, 1)
  let T := start.toTbl.lkIns 4 (Q, .free r)
  have a : TAct meaning start.toTbl r (.newlock 4 Q r) T (key 4 Q) :=
    .newlock 4 Q r (precise Q) rfl ⟨_, rfl⟩ (join_emp _) (join_comm (join_emp _))
  have mid := a.fitsAt_env trivial init.choose_spec
  have b : TAct meaning T (key 4 Q) (.newlock 5 R (key 4 Q)) σ.toTbl g :=
    .newlock 5 R _ (precise R) rfl rfl (join_emp _) (join_comm (join_emp _))
  exact b.fitsAt_env (σ := start.withTbl T) trivial mid.choose_spec

private theorem free : σ.lk.val 4 = some (.inl 1, .free r) := rfl

private theorem route : LockPath meaning 4 σ.toTbl g := by
  apply (lockPath_iff fit).mpr
  exact ⟨5, by decide, .single ⟨_, _, rfl, by decide⟩⟩

example : ¬ Repair meaning σ g 4 (.inl 1) r r' := by
  rw [repair_iff (r' := r') fit free ⟨rfl, rfl⟩]
  exact fun h => (by decide : 4 ∉ g.2.2.1.dom) h.1

example : Access meaning 3 σ.toTbl g :=
  path_access route fit rfl free (by simp [r, point_names])

private theorem bound : Supports (↑names : Set Nat) σ := by
  have p : supp r ⊆ names := by simp [names, r, point_names, Finset.insert_subset_iff]
  have k : supp (key 4 (.inl 1) : Resource Nat) ⊆ names := by
    simp [key, supp_cell, LCell.full, supp_inl, supp_name, names, Finset.insert_subset_iff]
  have tbl : Supports (↑names : Set Nat) (table 1 3 4 5) := by
    refine Tbl.supports_lkIns (Tbl.supports_lkIns Tbl.supports_nil (by decide) ?_) (by decide) ?_
    · intro π fix
      change (Sum.inl (π 1), LockE.free (π • r)) = _
      rw [fix 1 (by decide), (supports_iff_supp.mpr p) π fix]
    · intro π fix
      change (Sum.inr (π 4, π 1), LockE.free (π • key 4 (.inl 1))) = _
      rw [fix 1 (by decide), fix 4 (by decide), (supports_iff_supp.mpr k) π fix]
  have hem : Supports (↑names : Set Nat) (emp : Resource Nat) := fun π _ => NomSepAlg.smul_emp π
  exact Cfg.supports_iff.mpr ⟨tbl, FMap.supports_single (by decide)
    (supports_pair (fun π _ => Tree.smul_ret π _) hem), FMap.supports_empty, hem, FMap.supports_empty⟩

example : Edits meaning {6} names σ g (σ.withTbl (σ.toTbl.lkIns 4 (.inl 1, .free r'))) g := by
  have extra : supp r' ⊆ {6} ∪ supp r := by simp [r, r', point_names, Finset.insert_subset_iff]
  have held : supp g ⊆ names := by
    simp [g, key, supp_cell, LCell.full, supp_inr, supp_prod, supp_name, names, Finset.insert_subset_iff]
  exact (repair_path (G := {6}) (r' := r') route fit free ⟨rfl, rfl⟩ ⟨_, rfl⟩ extra (by decide) bound held).1
