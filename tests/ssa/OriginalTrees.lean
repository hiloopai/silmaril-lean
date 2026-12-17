module

import Silmaril.SSA.RestrictiveExits.Trees.Thms
import Silmaril.SSA.RestrictiveExits.Partial.Thms

/-! The scheduler's dead entry in Neel Krishnaswami's original threaded calculus. -/

open SSA SSA.Ref SSA.Std Silmaril.SSA.RestrictiveExits
open Uniform Partial
open scoped ProdAlg
noncomputable section

private abbrev T := thr ℕ
private abbrev D := CDer (specs ℕ) (eff ℕ) (ax ℕ)
private abbrev U : CAssn T [] := .emp
private abbrev K : LTyR T.parts [] (.arr .unit) := .arr .unit U.wk .none

-- Same resource, same partial grade, same tree, no inner equation.
example : D (.reg .part .top (Scheduler.one.emb T) U Fx.none) ∧
    D (.reg .part .top (Scheduler.two.emb T) U Fx.none) ∧
    (Scheduler.one.emb T).den () = (Scheduler.two.emb T).den () ∧
    ¬ D (.eqReg false .top (Scheduler.one.emb T) (Scheduler.two.emb T) U) :=
  ⟨(Scheduler.both U).1, (Scheduler.both U).2, Trees.den_eq T Scheduler.dead_entry (),
    Cycles.separate ⟨stPart T SepAlg.emp, rfl⟩⟩

example : CEqReg (teqEq ℕ) .top (Scheduler.one.emb T) (Scheduler.two.emb T) U :=
  Trees.heap_reg _ Scheduler.dead_entry (Scheduler.both U).1

example (E : EqSem T) :
    CEqLab E .top ((suspend Scheduler.one).emb T) ((suspend Scheduler.two).emb T) K :=
  Trees.heap_lab E (.lam_congr Scheduler.dead_entry.wk) (suspend_type (Scheduler.both U).1)

-- Keep the fork formulas and both the parent and child branches.
private abbrev child : CCtx T [] .top [] (.arr .unit) .reg :=
  .forkL Outer.Witness.empty Outer.Witness.empty (.sletR .top .hole)
    (.join (.var .z) Outer.Witness.jump)

example : (child.plug (Scheduler.one.emb T)).den () = (child.plug (Scheduler.two.emb T)).den () :=
  Trees.plug_eq child (Trees.den_eq T Scheduler.dead_entry) ()

example : PoolEqAt (child.plug (Scheduler.one.emb T)) (child.plug (Scheduler.two.emb T)) U :=
  Trees.plug_pool child Scheduler.dead_entry U
