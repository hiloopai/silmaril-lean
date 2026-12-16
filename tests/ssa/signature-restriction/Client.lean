module

import Silmaril.SSA.SignatureRestriction.Thms

/-! Public uses of signature restriction on Neel Krishnaswami's SC heap. -/

open SSA SSA.Nom SSA.Designated.Ref SSA.Designated.SC
open SSA.SignatureRestriction SSA.SignatureRestriction.Coins
open scoped SSA.ProdAlg

local notation "p" => restriction (B := baseDes) merge heap rfl rfl
local notation "a" => SignatureTransport.Restriction.annotations (N := thrDes) p std

-- The same annotation map as for derivations, including a non-injective map of sorts.
example : merge.base (.loc, true) = merge.base (.loc, false) := rfl

example : coin false ≠ coin true ∧ (a).term (coin false) = (a).term (coin true) :=
  ⟨different, same_image⟩

example : PoolEqAt (coin false) (coin true) .emp := coins_equal

example : CValidReg exits (coin true) .emp := by
  have hc := (validReg_iff (B := baseDes) (N := thrDes) merge heap rfl rfl std exits (coin false) .emp).mpr coin_valid
  rw [same_image] at hc
  exact (validReg_iff (B := baseDes) (N := thrDes) merge heap rfl rfl std exits (coin true) .emp).mp hc

-- Strict and independently chosen ghost sorts.
example (k : Bool) :
    (specification (B := baseDes) (k := k) merge heap rfl rfl
      Designated.SC.Std.flipSpec .unit rfl).Valid False :=
  specification_valid (B := baseDes) (k := k) merge heap rfl rfl
    Designated.SC.Std.flipSpec .unit rfl Designated.SC.Std.flipSpec_valid

example (k : Bool) : (Coins.spec k).Valid False := coin_contract k

-- No client-side proof of safety, absence of other opcodes or finite execution.
example (k : Bool) (w : Heap ℕ) :
    model.Mt.withSched.Blocked (run (St.init (Tree.forget ((coin k).den PUnit.unit)))) w ↔
      heap.Mt.withSched.Blocked (run (St.init (Tree.forget (((a).term (coin k)).den PUnit.unit)))) w :=
  (scheduled_reg (B := baseDes) (N := thrDes) merge heap rfl rfl std
    SSA.Std.equivariantD16 (coin k) PUnit.unit w).blocked

example (w : Heap ℕ) :
    model.Mt.withSched.out (run (St.init (Tree.forget ((coin false).den PUnit.unit)))) w =
      model.Mt.withSched.out (run (St.init (Tree.forget ((coin true).den PUnit.unit)))) w := by
  have eq := fun k => (scheduled_reg (B := baseDes) (N := thrDes) merge heap rfl rfl std
    SSA.Std.equivariantD16 (coin k) PUnit.unit w).outcomes
  have hf := eq false
  rw [same_image] at hf
  exact hf.trans (eq true).symm
