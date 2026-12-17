module

public import Silmaril.SSA.LabelHandoffs.Example.Defs

public noncomputable section
namespace SSA.LabelHandoffs.Example.Proofs
open Ref SSA.Std RecordDerivations
open RecordBasis.Example (Loc)
open RecordObstruction (Bit)

-- Inversion of weakening as in SSA.WitnessCuts.
private theorem lost {P : Assn I [Loc,Bit]} (h : Omits (checked P)) :
    ∃ Q : Assn I [.unit,Loc], Q.ren Ren.wk.lift.lift = P.wk := by
  obtain ⟨z, e⟩ := h
  cases z <;> simp only [RTm.wk, RTm.ren, checked] at e <;> injection e
  subst_vars
  simp only [heq_eq_eq] at *
  rename_i et es
  cases ‹RTm I [] Stop (.lab Next)› <;> simp only [RTm.ren] at et <;> injection et
  rename_i er
  cases ‹RTm I [Loc] Stop .reg› <;> simp only [RTm.ren, look] at er <;> injection er
  subst_vars
  simp only [heq_eq_eq] at *
  exact ⟨‹Assn I [.unit,Loc]›, by assumption⟩

theorem uses_witness : ¬ Omits (checked selected) := by
  intro h
  obtain ⟨Q, he⟩ := lost h
  have same (b : I.ty Bit) : selected.sat (((),b), 0) = Q.sat (((),0), ()) := by
    have eq := congrArg (fun Z : Assn I [.unit,Loc,Bit] => Z.sat ((((),b),0),())) he.symm
    change _ = Q.sat (I.renEnv Ren.wk.lift.lift ((((),b),0),())) at eq
    rwa [Model.renEnv_lift, Model.renEnv_lift, Model.renEnv_wk] at eq
  let w := Heap.single 3 (.num 0 : Val ℕ)
  have hw : w ∈ selected.sat (((),.inl ()),0) :=
    .inl ⟨⟨3,rfl⟩, by simp [Assn.wk, Assn.map, Assn.eqTop, Assn.pure, Model.val]⟩
  rw [same, ← same (.inr ())] at hw
  rcases hw with ⟨_,no⟩ | ⟨one,_⟩
  · simp [Assn.wk, Assn.map, Assn.eqTop, Assn.pure, Model.val] at no
  · exact Set.disjoint_left.mp ((RecordBasis.Example.cells_reduced Nat.zero_ne_one).disjoint ((),0))
      (show w ∈ (RecordBasis.Example.cell 0).sat ((),0) from ⟨3,rfl⟩) one

end SSA.LabelHandoffs.Example.Proofs
