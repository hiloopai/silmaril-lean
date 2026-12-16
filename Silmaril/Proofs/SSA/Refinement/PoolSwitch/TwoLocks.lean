module

public import Silmaril.SSA.Refinement.PoolSwitch.TwoLocks.Defs
import Silmaril.SSA.Refinement.ThreadAxioms.Halves.Thms
import Silmaril.SSA.Refinement.OpenLock.Correspondence.Thms

/-! Transfer both endpoint validities and the stuckness witness by equality of denotations. -/

public section

namespace SSA.Designated.Ref.PoolSwitch.TwoLocks.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.Designated.SC
open SC.Std (model thr)
open SSA.Interpreted.Ref.ThreadAxioms

private theorem left_den (γ : (model ℕ).env vars) : left.den γ = Halves.left.den γ := by
  trans Refinement.OpenLock.pair γ.2 γ.1.2 (Tree.ret PUnit.unit)
  · rw [left, CTm.den_acquire, CTm.den_acquire, Interpretation.val_lg, Interpretation.val_lg]
    rw [SC.Std.val_var_s, SC.Std.val_var_z, SC.Std.val_var_z]
    rfl
  · symm
    rw [Halves.left, Interpreted.Ref.CTm.den_acquire, Interpreted.Ref.CTm.den_acquire,
      Interpreted.Ref.Interpretation.val_lg, Interpreted.Ref.Interpretation.val_lg]
    rw [Interpreted.SC.Std.val_var_s, Interpreted.SC.Std.val_var_z, Interpreted.SC.Std.val_var_z]
    rfl

private theorem right_den (γ : (model ℕ).env vars) : right.den γ = Halves.right.den γ := by
  trans Refinement.OpenLock.pair γ.1.2 γ.2 (Tree.ret PUnit.unit)
  · rw [right, CTm.den_acquire, CTm.den_acquire, Interpretation.val_lg, Interpretation.val_lg]
    rw [SC.Std.val_var_s, SC.Std.val_var_z, SC.Std.val_var_z]
    rfl
  · symm
    rw [Halves.right, Interpreted.Ref.CTm.den_acquire, Interpreted.Ref.CTm.den_acquire,
      Interpreted.Ref.Interpretation.val_lg, Interpreted.Ref.Interpretation.val_lg]
    rw [Interpreted.SC.Std.val_var_s, Interpreted.SC.Std.val_var_z, Interpreted.SC.Std.val_var_z]
    rfl

theorem valid : CValidReg post left pre ∧ CValidReg post right pre ∧ PoolEqAt left right pre := by
  refine ⟨?_, ?_, ?_⟩
  · intro γ q hq D hD hp
    rw [left_den]
    exact Halves.valid.1 γ q hq D hD hp
  · intro γ q hq D hD hp
    rw [right_den]
    exact Halves.valid.2.1 γ q hq D hD hp
  · intro γ q hq D hD hp
    rw [left_den, right_den]
    exact Halves.valid.2.2 γ q hq D hD hp

theorem fails : ¬ PoolEqAtR left right pre := by
  intro h
  obtain ⟨γ, q, hq, D, hD, hp, bad, _⟩ := Halves.incomparable
  have obs := (h γ q hq D hD hp).1.2
  rw [left_den, right_den] at obs
  exact bad obs

end SSA.Designated.Ref.PoolSwitch.TwoLocks.Proofs
