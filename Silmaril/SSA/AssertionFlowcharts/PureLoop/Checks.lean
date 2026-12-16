module

public import Silmaril.SSA.AssertionFlowcharts.PureLoop.Thms
public import Silmaril.SSA.AssertionFlowcharts.UnitAction.Model

/-! A tag test with a terminating input and a nonterminating input. -/

namespace Silmaril.SSA.AssertionFlowcharts.PureLoop.Checks

open _root_.SSA Ref AssertionCompleteness UnitAction

private abbrev Bit : UnitAction.sig.Ty := .sum .unit .unit

private def test : Transition [Bit] .unit Bit :=
  .case (.var (.s .z)) (.inl (.var (.s (.s .z)))) (.inr .unit)

variable (i : World)

private theorem pass : Ends i.model test (.unit, .inl .unit) (.inl .unit) .unit :=
  .exit (by simp only [test, Model.val, Model.var])

private theorem never {y a} : ¬ Ends i.model test (.unit, .inr .unit) y a := by
  intro path
  induction path with
  | exit h => simp only [test, Model.val, Model.var, reduceCtorEq] at h
  | step _ _ ih => exact ih

private theorem returns_input {γ y a} (h : Ends i.model test γ y a) : y = γ.2 := by
  induction h with
  | exit he => cases γ with | mk _ b => cases b <;> simp_all [test, Model.val, Model.var]
  | step _ _ ih => exact ih

example : (realize i.model (run test .unit)).den (.unit, .inl .unit) = Tree.ret (.inl .unit) :=
  den_ret (pass i)

example : (realize i.model (run test .unit)).den (.unit, .inr .unit) = ⊥ :=
  den_bot (fun ⟨_, path⟩ => never i path)

/-- The postcondition requires the original input on every exit.
The subdivided loop takes two transitions for each original round. -/
example : Control (specs i.model) i.eff (.arr Bit (.eqTop (.var .z)) .none)
    (realize i.model (run test .unit)) (realize i.model (run (subdivide test) (.inl .unit))) .top := by
  apply subdivide_control (fun _ => rfl)
  intro γ y w _ path
  simpa [Assn.eqTop, Assn.pure, Model.val, Model.var] using returns_input i path

end Silmaril.SSA.AssertionFlowcharts.PureLoop.Checks
