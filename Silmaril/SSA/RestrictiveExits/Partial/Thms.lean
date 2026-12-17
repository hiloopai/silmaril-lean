module

public import Silmaril.SSA.RestrictiveExits.Partial.Defs
public import Silmaril.SSA.RestrictiveExits.Outer.Thms
import Silmaril.Proofs.SSA.RestrictiveExits.Partial.Separate
import Silmaril.Proofs.SSA.RestrictiveExits.Partial.Labels

/-! Partial comparison of real terms on Neel Krishnaswami's threaded heap. -/

public section
namespace Silmaril.SSA.RestrictiveExits.Partial
open _root_.SSA _root_.SSA.Ref _root_.SSA.Std
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}
  {L : LTyR (thr N).parts Γ l} {P : CAssn (thr N) Γ} {r s : Reg sig Γ l}
  {b : Bool} {μ : Mode} {φ ε δ : Fx}
local notation "T" => thr N
local notation "D" => CDer (specs N) (eff N) (ax N)

/-- Wrapping a real region preserves its mode, stoup and effect. -/
theorem suspend_type (d : D (.reg μ L (r.emb T) P ε)) :
    D (.lab μ L ((suspend r).emb T) (.arr .unit P.wk ε)) :=
  Arguments.suspend_type d

/-- The unit label preserves and reflects *derivable* equations at either flag.
The typings may have different grades and the label equation can use any grade. -/
theorem suspend_iff (d : D (.reg .part L (r.emb T) P ε)) (e : D (.reg .part L (s.emb T) P δ)) :
    D (.eqLab b L ((suspend r).emb T) ((suspend s).emb T) (.arr .unit P.wk φ)) ↔
    D (.eqReg b L (r.emb T) (s.emb T) P) :=
  Arguments.suspend_iff d e

/-- The loop obligation for partial region lifting is also necessary and
sufficient for partial label lifting with identical entry promises. -/
theorem label_iff : LabelS8 N b ↔ Uniform.LoopS8 (specs N) (eff N) (ax N) b :=
  Arguments.label_iff

theorem region_iff_label : Uniform.RegionS8 (specs N) (eff N) (ax N) b ↔ LabelS8 N b :=
  Uniform.heap_iff.trans label_iff.symm

open Uniform
variable {U : CAssn (thr N) []} {w : Heap N} {A : Outer.Law → Prop}

/-- Ordinary heap inputs already separate the two layouts despite arbitrary
inner steps, all eleven outer exchanges and both lock cancellations. -/
theorem separate (h : stPart T w ∈ U.sat ()) :
    ¬ Outer.Der (specs N) (eff N) (ax N) withoutForkCancellation
      (.eqReg true .top (Scheduler.one.emb T) (Scheduler.two.emb T) U) :=
  HeapTest.Locks.separate h

/-- The label obstruction works at any incoming grade, including the
common partial grade of the two endpoints. -/
theorem separate_lab (h : stPart T w ∈ U.sat ()) (φ : Fx) :
    ¬ Outer.Der (specs N) (eff N) (ax N) withoutForkCancellation
      (.eqLab true .top ((suspend Scheduler.one).emb T)
        ((suspend Scheduler.two).emb T) (.arr .unit U.wk φ)) :=
  HeapTest.Locks.labels h φ

/-- Any selection deriving this real scheduler comparison on an ordinary
heap must contain a law serializing a forked child. -/
theorem needs_fork (h : stPart T w ∈ U.sat ())
    (d : Outer.Der (specs N) (eff N) (ax N) A
      (.eqReg true .top (Scheduler.one.emb T) (Scheduler.two.emb T) U)) :
    A .forkJoin ∨ A .forkFirst := by
  by_contra a
  exact separate h (d.mono fun _ c => ⟨fun e => a (.inl (e ▸ c)), fun e => a (.inr (e ▸ c))⟩)

end Silmaril.SSA.RestrictiveExits.Partial
