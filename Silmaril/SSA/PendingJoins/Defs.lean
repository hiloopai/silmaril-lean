module

public import Silmaril.SSA.Krishnaswami.Std.AxAgree.Thms

/-!
# Pending and immediate joins in Neel Krishnaswami's threaded calculus

Independent constructions for the original *ssa-v2* standard heap.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/pending-joins.md`.
-/

@[expose] public section
noncomputable section

namespace Silmaril.SSA.PendingJoins

open _root_.SSA _root_.SSA.Ref _root_.SSA.Std
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}
local notation "T" => thr N

/-- The region has no ordinary exit. Thread operations and ghost code are allowed. -/
abbrev NoExit (N : Type) [DecidableEq N] [Infinite N] (Γ : Ctx sig) :=
  CTm (thr N) Γ .top .reg

/-- Partial typing from the empty resource. Every grade weakens to `Fx.none`. -/
def FromEmpty (r : NoExit N Γ) : Prop :=
  CDer (specs N) (eff N) (ax N) (.reg .part .top r .emp Fx.none)

/-- Actual outer derivability with every original rule and law available. -/
def EqualAt (P : CAssn T Γ) (r s : NoExit N Γ) : Prop :=
  CDer (specs N) (eff N) (ax N) (.eqReg true .top r s P)

/-- The child receives and promises the empty part at level zero. -/
def empty : FmlIn T Γ := BodyIn.emp.fml 0

/-- Adapt the empty exit type to the unit exit required of a child. -/
def child (r : NoExit N Γ) : CTm T Γ (.arr .unit) .reg := .slet .top r

/-- The parent can use the new handle in the first slot of its context. -/
def spawn (r : NoExit N Γ) (s : NoExit N (.base .tid :: Γ)) : NoExit N Γ :=
  .fork empty empty (child r) s

/-- Spawn `r` and run `s` without joining or detaching the child. -/
def parallel (r s : NoExit N Γ) : NoExit N Γ := spawn r s.wk

/-- Wait for the same child before running `s`. -/
def joined (r s : NoExit N Γ) : NoExit N Γ := spawn r (.join (.var .z) s.wk)

end Silmaril.SSA.PendingJoins
