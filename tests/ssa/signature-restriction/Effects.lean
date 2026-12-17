module
import Silmaril.SSA.SignatureRestriction.RunOrder.Meaning.Thms
import Silmaril.SSA.SignatureRestriction.Example.Thms
import Silmaril.SSA.KrishnaswamiRunOrder.Compatibility.Standard.Thms

open SSA SSA.Designated.Ref SSA.Designated.SC
open SSA.SignatureRestriction SSA.SignatureRestriction.Coins
open scoped SSA.ProdAlg

local notation "p" => restriction (B := baseDes) merge heap rfl rfl
local notation "e" => equivariant (B := baseDes) merge heap rfl rfl SSA.Std.equivariantD16
local notation "i" => noInvent (B := baseDes) merge heap rfl rfl SSA.Std.noInventD16
local notation "l" => localActions (B := baseDes) merge heap rfl rfl SSA.Std.localActD16

local notation "dst" => Designated.SC.Std.eff ℕ
local notation "A" => Designated.SC.Std.ax ℕ
local notation "src" => SignatureTransport.Restriction.effects (N := thrDes) p std dst
local notation "a" => SignatureTransport.Restriction.annotations (N := thrDes) p std

-- The whole revised table transfers with no use of the heap's nonblocking theorem.
example : (EqSem.poolR thr e i Heap.w1 l).SatRun (EffSem.std e i Heap.w1 l)
    src ((p).axioms (N := thrDes) std A) true := by
  intro Γ ξ k J r v H hl hr hv
  exact Revised.strict_outerSat (N := thrDes) p std SSA.Std.equivariantD16 SSA.Std.noInventD16
    Heap.w1 SSA.Std.localActD16 RunOrder.SC.Std.sat_poolEq_proved hl hr hv

-- Forget the read-only and determinacy promises. This map cannot preserve the unit grade.
private def weaken (δ : Fx) : Fx := δ.both Fx.nbOnly

example : ¬ ∃ m : SignatureTransport.Grades (N := thrDes) p std src dst,
    ∀ (δ : (src).E []), m.grade δ = weaken δ := by
  rintro ⟨m, h⟩
  have hh : Fx.one = weaken Fx.one := (m.one (Γ := [])).symm.trans (h Fx.one)
  have bad : (weaken Fx.one).ro := hh ▸ (show Fx.one.ro from trivial)
  exact bad.2

example (j : CJudg thr src) (hj : j.Valid (EffSem.std e i Heap.w1 l)) :
    ((a).image (H := dst) weaken j).Valid (Designated.SC.Std.effSem ℕ) :=
  Revised.valid (G := dst) (E := src) (N := thrDes) p std SSA.Std.equivariantD16 SSA.Std.noInventD16
    Heap.w1 SSA.Std.localActD16 weaken (fun δ => Fx.both_le_left δ Fx.nbOnly) hj

-- Reuse the released two-lock witness. The smaller alphabet has only
-- two coin instructions, but lock operations belong to the thread calculus.
noncomputable section

private abbrev vars : Ctx sig := [.base thr.lck, .base thr.lck]
private def preL : CAssn thr vars := ⟨PoolSwitch.TwoLocks.pre.sat, PoolSwitch.TwoLocks.pre.smul_mem⟩
private def postL : LTyR thr.parts vars (.arr .unit) := .arr .unit .top Fx.one
private def first : CTm thr vars (Comp.all9BA _) (.arr .unit) .reg :=
  .acquire (.var .z) (.acquire (.var (.s .z)) (.app .stoup .unit))
private def second : CTm thr vars (Comp.all9BA _) (.arr .unit) .reg :=
  .acquire (.var (.s .z)) (.acquire (.var .z) (.app .stoup .unit))

example : ¬ (EqSem.poolR thr e i Heap.w1 l).Sat (EffSem.std e i Heap.w1 l)
    src ((p).axioms (N := thrDes) std A) true := by
  intro hs
  have sw : PoolSwitch.ValidSwaps thr := (Revised.historical_iff_swaps (N := thrDes) p std SSA.Std.equivariantD16
    SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 RunOrder.SC.Std.sat_poolEq_proved).mp hs
  have h₁ := (validReg_iff (N := thrDes) merge heap rfl rfl std postL first preL).mp
    PoolSwitch.TwoLocks.valid.1
  have h₂ := (validReg_iff (N := thrDes) merge heap rfl rfl std postL second preL).mp
    PoolSwitch.TwoLocks.valid.2.1
  have bad : PoolEqAtR first second preL :=
    sw (ξ := Comp.all9BA vars) (L := postL) (P := preL) (.var .z) (.var (.s .z)) (.app .stoup .unit) h₁ h₂
  exact PoolSwitch.TwoLocks.fails ((poolEqAtR_iff (N := thrDes) merge heap rfl rfl std first second preL).mpr bad)

end
