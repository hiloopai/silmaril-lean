module

public import Silmaril.SSA.AssertionFlowcharts.Nested.Example
import Silmaril.Proofs.SSA.AssertionFlowcharts.Nested.Const

public section

namespace Silmaril.SSA.AssertionFlowcharts.Nested.Proofs

open _root_.SSA Ref Example AssertionCompleteness

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig} (I : Model N S W)

theorem left : (realize I (nested S)).den (.unit, .inl .unit) = Tree.ret (.inr .unit) := by
  change (Tree.dagger ((realize I (blocks S)).den (.unit, .inl .unit)) (.inl .unit)).bind Tree.ret = _
  rw [Tree.bind_ret, Tree.dagger_fix]
  simp only [blocks, realize, RTm.den, Model.val, Model.var, Tree.ret_bind]
  rfl

theorem right : (realize I (nested S)).den (.unit, .inr .unit) = ⊥ := by
  let b := (realize I (blocks S)).den (.unit, .inr .unit)
  have step : b (.inl .unit) = Tree.ret (.inr (.inr .unit)) := by
    simp only [b, blocks, realize, RTm.den, Model.val, Model.var]
  have stop : b (.inr .unit) = ⊥ := spin_bot (l := .prod (Labels S) (Labels S))
    (Γ := [Bit S]) (I := I) (.unit, .inr .unit)
  change (Tree.dagger b (.inl .unit)).bind Tree.ret = _
  rw [Tree.bind_ret, Tree.dagger_of_silent_step step, Tree.dagger_fix, stop, Tree.bot_bind]

theorem agree (γ : I.env [Bit S]) : (realize I (nested S)).den γ = (realize I (direct S)).den γ := by
  rcases γ with ⟨⟨⟩, ⟨⟩ | ⟨⟩⟩
  · rw [left]
    simp only [direct, realize, RTm.den, Model.val, Model.var]
  · rw [right]
    simpa only [direct, realize, spin, RTm.den, Model.val, Model.var] using
      (spin_bot (l := Labels S) (Γ := [.unit, Bit S]) (I := I) ((.unit, .inr .unit), .unit)).symm

end Silmaril.SSA.AssertionFlowcharts.Nested.Proofs
