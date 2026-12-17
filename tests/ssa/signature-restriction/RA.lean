module

import Silmaril.SSA.SignatureRestriction.RA.Thms
import Silmaril.SSA.SignatureRestriction.Example.Thms

/-! A contraction on both sorts and instructions in Neel Krishnaswami's RA heap. -/

open SSA SSA.Nom SSA.Designated.Ref
open SSA.SignatureRestriction SSA.SignatureRestriction.Coins
open scoped SSA.ProdAlg

local notation "p" => restriction (B := baseDes) merge heap rfl rfl
local notation "a" => SignatureTransport.Restriction.annotations (N := thrDes) p std
local notation "R" => Viewed.restricted p (RAV.overT ℕ)

-- A genuine overlay on the source machine. The erasure and the currency test are unchanged.
example : (R).erase = (RAV.overT ℕ).erase ∧ (R).Cur = (RAV.overT ℕ).Cur := ⟨rfl, rfl⟩

example : RValidReg R exits (fun γ => (coin false).den γ)
    (fun γ => (.emp : CAssn thr []).sat γ) :=
  (rValidReg_iff R).mpr coin_valid

-- The two instructions return the actual choice bit. Both implement the same target region.
private theorem agrees (k : Bool) :
    Viewed.Agrees (R).MR (RAV.overT ℕ).MR
      (St.init (Tree.forget ((coin k).den PUnit.unit)))
      (St.init (Tree.forget (((a).term (coin k)).den PUnit.unit))) :=
  Viewed.scheduled_reg (N := thrDes) p std (RAV.overT ℕ).equivariant (coin k) PUnit.unit

example (v : RAV.Views ℕ) (m : RAV.Mem ℕ) :
    RAV.outR (R).MR (St.init (Tree.forget ((coin false).den PUnit.unit)), v) m =
      RAV.outR (R).MR (St.init (Tree.forget ((coin true).den PUnit.unit)), v) m := by
  have hf := (agrees false).out v m
  have he : (a).term (coin false) = (a).term (coin true) := same_image
  rw [he] at hf
  exact hf.trans ((agrees true).out v m).symm

example (P : Set (RA.View ℕ × RAV.Mem ℕ)) (Q : Set ((PUnit ⊕ PUnit) × RA.View ℕ × RAV.Mem ℕ)) :
    RAV.RPoolTripleTotalV (R).MR (St.init (Tree.forget ((coin false).den PUnit.unit))) P Q ↔
      RAV.RPoolTripleTotalV (R).MR (St.init (Tree.forget ((coin true).den PUnit.unit))) P Q := by
  have hf := (agrees false).total P Q
  have he : (a).term (coin false) = (a).term (coin true) := same_image
  rw [he] at hf
  exact hf.trans ((agrees true).total P Q).symm
