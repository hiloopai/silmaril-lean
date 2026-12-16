module

import Silmaril.SSA.RestrictiveExits.Cycles.Thms

open SSA SSA.Ref SSA.Std Silmaril.SSA.RestrictiveExits
open scoped ProdAlg
open Uniform

noncomputable section

private abbrev T := thr ℕ
private abbrev D := CDer (specs ℕ) (eff ℕ) (ax ℕ)
private abbrev r := Scheduler.one.emb T
private abbrev s := Scheduler.two.emb T

example : LEqv Scheduler.one Scheduler.two ∧
    D (.reg .part .top r .emp Fx.none) ∧ D (.reg .part .top s .emp Fx.none) ∧
    ¬ D (.eqReg false .top r s .emp) := by
  obtain ⟨d, e⟩ := Scheduler.both (𝔸 := ℕ) .emp
  exact ⟨Scheduler.dead_entry, d, e, Cycles.separate (P := .emp) ⟨_, rfl⟩⟩

example : ¬ LoopS8 (specs ℕ) (eff ℕ) (ax ℕ) false :=
  Cycles.not_loopS8

private abbrev R : FmlIn T [] := BodyIn.emp.fml 0

example (b : Bool) :
    D (.eqReg b .top (.newlock R (.destroy (.var .z) s.wk)) s (R.assn.star .emp)) ↔ b = true := by
  apply Cycles.cancel_lock_iff
  rw [SSA.Std.star_emp, show R.assn = Assn.emp from fml_emp_assn 0]
  exact ⟨_, rfl⟩
