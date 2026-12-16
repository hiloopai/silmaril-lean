module

import Silmaril.SSA.RestrictiveExits.Outer.Thms
import Silmaril.SSA.RestrictiveExits.Terminating.Thms

/-! Public clients for the two flags and the exchange laws of Krishnaswami's heap. -/

open SSA SSA.Ref SSA.Std Silmaril.SSA.RestrictiveExits
open scoped ProdAlg
open Uniform Outer

noncomputable section

private abbrev T := thr ℕ
private abbrev D := CDer (specs ℕ) (eff ℕ) (ax ℕ)
private abbrev E := Outer.Der (specs ℕ) (eff ℕ) (ax ℕ)
private abbrev one := Scheduler.one.emb T
private abbrev two := Scheduler.two.emb T

-- A strict chain of theories. These are inhabited, typed law instances.
example : E exchanges (Witness.commute.judg true) ∧ ¬ D (Witness.commute.judg false) :=
  detach_newlock (by decide)

example : D (Witness.first.judg true) ∧ ¬ E exchanges (Witness.first.judg true) := by
  obtain ⟨d, e⟩ := fork_first (𝔸 := ℕ) (A := fun c => c = .forkFirst) rfl
  exact ⟨d.pinned, e⟩

-- Neither the same partial grade nor the availability of all exchanges suffices.
example : LEqv Scheduler.one Scheduler.two ∧
    D (.reg .part .top one .emp Fx.none) ∧ D (.reg .part .top two .emp Fx.none) ∧
    ¬ E exchanges (.eqReg true .top one two .emp) := by
  obtain ⟨d, e⟩ := Scheduler.both (𝔸 := ℕ) .emp
  exact ⟨Scheduler.dead_entry, d, e, Outer.separate (P := .emp) ⟨_, rfl⟩⟩

example (A : Law → Prop) (d : E A (.eqReg true .top one two .emp)) :
    A .forkJoin ∨ A .forkFirst ∨ A .newlockDestroy ∨ A .acquireRelease :=
  needs_cancellation (P := .emp) ⟨_, rfl⟩ d

-- Total real code lifts regardless of the choice of outer laws.
example (A : Law → Prop) {Γ : Ctx sig} {l : sig.LTy} {r s : Reg sig Γ l}
    {L : LTyR T.parts Γ l} {P : CAssn T Γ} {ε : Fx}
    (a : LEqv r s) (d : D (.reg .tot L (r.emb T) P ε)) :
    E A (.eqReg true L (r.emb T) (s.emb T) P) :=
  .base (Terminating.heap_reg a d)
