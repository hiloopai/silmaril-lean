module

import Silmaril.SSA.RestrictiveExits.Partial.Thms

/-! Same-grade partial clients for Neel Krishnaswami's threaded S8. -/

open SSA SSA.Ref SSA.Std Silmaril.SSA.RestrictiveExits
open Uniform Partial
open scoped ProdAlg
noncomputable section

private abbrev T := thr ℕ
private abbrev D := CDer (specs ℕ) (eff ℕ) (ax ℕ)
private abbrev selected := Outer.Der (specs ℕ) (eff ℕ) (ax ℕ) withoutForkCancellation
private abbrev U : CAssn T [] := .emp
private abbrev K : LTyR T.parts [] (.arr .unit) := .arr .unit U.wk .none

example : stPart T SepAlg.emp ∈ U.sat () := rfl

example : LEqv Scheduler.one Scheduler.two ∧
    D (.reg .part .top (Scheduler.one.emb T) U Fx.none) ∧
    D (.reg .part .top (Scheduler.two.emb T) U Fx.none) ∧
    ¬ selected (.eqReg true .top (Scheduler.one.emb T) (Scheduler.two.emb T) U) :=
  ⟨Scheduler.dead_entry, (Scheduler.both U).1, (Scheduler.both U).2,
    Partial.separate (w := SepAlg.emp) rfl⟩

example : LEqv (suspend Scheduler.one) (suspend Scheduler.two) ∧
    D (.lab .part .top ((suspend Scheduler.one).emb T) K) ∧
    D (.lab .part .top ((suspend Scheduler.two).emb T) K) ∧
    ¬ selected (.eqLab true .top ((suspend Scheduler.one).emb T) ((suspend Scheduler.two).emb T) K) :=
  ⟨.lam_congr Scheduler.dead_entry.wk, suspend_type (Scheduler.both U).1,
    suspend_type (Scheduler.both U).2, separate_lab (w := SepAlg.emp) rfl .none⟩

-- The correspondence holds in the full calculus.
example : D (.eqLab true .top ((suspend Scheduler.one).emb T) ((suspend Scheduler.two).emb T) K) ↔
    D (.eqReg true .top (Scheduler.one.emb T) (Scheduler.two.emb T) U) :=
  suspend_iff (Scheduler.both U).1 (Scheduler.both U).2

example : LabelS8 ℕ true ↔ LoopS8 (specs ℕ) (eff ℕ) (ax ℕ) true := label_iff

example : ¬ LabelS8 ℕ false :=
  fun h => Cycles.not_regionS8 (region_iff_label.mpr h)

#print axioms Silmaril.SSA.RestrictiveExits.Partial.region_iff_label
#print axioms Silmaril.SSA.RestrictiveExits.Partial.needs_fork
#print axioms Silmaril.SSA.RestrictiveExits.Partial.separate_lab
